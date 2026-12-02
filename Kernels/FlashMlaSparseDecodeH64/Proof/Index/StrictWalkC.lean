-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.ControlPath
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
import Lemmas.V5.Step.OutRun
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.BarrierAddr
public import Lemmas.V5.Machine
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.SharedAccess
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.Sync
import Mathlib.Tactic.FinCases
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard5
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.ReturnV5
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard4
public import Kernels.FlashMlaSparseDecodeH64.Proof.Iface.MemRows
public import Kernels.FlashMlaSparseDecodeH64.Data.Indices
import Lemmas.V5.SiteStep.Sync
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Seg
import Lemmas.V5.Cert.SymExec
import Lemmas.V5.Core.Values
public import Lemmas.V5.ThreadKit

section

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

section

public section

/-! # The index warp as a control machine

Warp 7 of warpgroup 1, all 32 lanes, from its first event (`ixFirst`, `Lib/IndexVal.lean`) to
the `ret`. The sites are `IxSite` (`Lib/IndexSites.lean`). The machine follows every outcome of
the code's control: the length loads continue with the recorded word, every branch is the code's
test on the control words (`IxCtl`), a failed poll stays. Per block of either loop it loads the
next block's index pair (skipped on the loop's last block), waits on the slot's
`valid_coord_free`, shuffles, stores the lane's coordinate pair and (lanes `0 mod 4`) the quad's
validity byte, and arrives on the slot's `valid_coord_ready`. The two loops continue one ring.

**Choice: a control machine, the index values by havoc.** The index words the pair loads return,
the index arrays' addresses and everything computed from them (the coordinates, the validity
bits, the shuffles' words; `ixData`) are not stated: the loads continue on any payload, the
shuffles on any word. No branch, wait, arrival or store ADDRESS reads them, so the shapes of all
events but the loads' addresses are exact. The values matter only to the protocol of the
coordinate ring's contents; deferred safety admits the concrete
continuation's faults on them (a `div.u32` by a zero page size). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- A state: the site, the element of a two-element access, the elements read so far and the
control words. -/
structure D where
  site : IxSite
  el : Nat := 0
  ac : List Value := []
  c : IxCtl := {}

/-- The state at a site's first element. -/
abbrev ofC (p : IxSite × IxCtl) : D := ⟨p.1, 0, [], p.2⟩

/-- The index pairs' loads, the only sites that accumulate elements. -/
@[expose]
def isLd : IxSite → Bool
  | .pre | .pf | .xpre | .xpf => true
  | _ => false

/-- The first word of an index pair's load, as the accumulator keeps it (`0` if it keeps none). -/
@[expose]
def D.w0 (d : D) : BitVec 64 :=
  match d.ac with
  | [.bits _ y] => y
  | _ => 0

/-- The elements of an index pair read so far: the first word, a 32-bit one. -/
@[expose]
def D.acc (d : D) : List Value :=
  match d.el with
  | 0 => []
  | _ + 1 => cond (isLd d.site) [.bits 32 d.w0] []

/-- Every site has an element. -/
theorem IxSite.elems_pos (s : IxSite) : 0 < s.elems := by
  cases s <;> decide

/-! ### The loops -/

/-- The main loop's head (pcs 2426–2428): the counter advances; the next block's pair is loaded
unless this is the last block. -/
@[expose, irreducible] def mainTop (c : IxCtl) : IxSite × IxCtl :=
  let c1 := { c with cnt := addi c.cnt 1 }
  if scmp .ge .s c1.cnt (ixNmin c1.l0 c1.l1) then (.wA, c1) else (.pf, c1)

/-- The main loop's entry (pcs 2414–2425): counters, slot and parity at zero, the next pair is
the current one. -/
@[expose, irreducible] def mainEntry (P : Params) (L : Launch) (g : Nat) (c : IxCtl) :
    IxSite × IxCtl :=
  mainTop { c with
    neg := neg32 (ixNmin c.l0 c.l1), par := false, cnt := i32 0, slot := 0, wpos := ixPos0 L g,
    aptr := ixAp0 P L g, n0 := c.m0, n1 := c.m1 }

/-- After the first pair (pcs 2404–2409): the main loop, or past it (the code tests again). -/
@[expose, irreducible] def afterPre (P : Params) (L : Launch) (g : Nat) (c : IxCtl) :
    IxSite × IxCtl :=
  if scmpi .lt .s (ixNmin c.l0 c.l1) 1 then ixNoMain c else mainEntry P L g c

/-- The end of a main block (pcs 2477–2494): parity, slot and counter advance; the next pair
becomes the current one. -/
@[expose, irreducible] def mainEnd (c : IxCtl) : IxSite × IxCtl :=
  let c1 := { c with
    par := ixParNext c.par c.slot, slot := c.slot + 1, neg := addi c.neg 1,
    wpos := addi c.wpos 64, aptr := addi64 c.aptr 256, m0 := c.n0, m1 := c.n1 }
  if scmpi .ne .b c1.neg 0 then mainTop c1 else ixMainDone c1

/-- The extra loop's head (pcs 2512–2514). -/
@[expose, irreducible] def xTop (c : IxCtl) : IxSite × IxCtl :=
  let c1 := { c with xb := addi c.xb 1 }
  if scmp .ge .s c1.xb (ixNblk c1.l0 c1.l1) then (.wB, c1) else (.xpf, c1)

/-- After the extra cache's first pair (pcs 2502–2511): the barrier (the code tests again), or the
extra loop with its negative counter. -/
@[expose, irreducible] def afterXpre (L : Launch) (g : Nat) (c : IxCtl) : IxSite × IxCtl :=
  if scmp .ge .s c.xb (ixNblk c.l0 c.l1) then (.bar, c)
  else xTop { c with
    xn := sub32 c.xb (ixNblk c.l0 c.l1), xa := ixXa0 L g, f0 := c.e0, f1 := c.e1 }

/-- The end of an extra block (pcs 2566–2582). -/
@[expose, irreducible] def xEnd (c : IxCtl) : IxSite × IxCtl :=
  let c1 := { c with
    par := ixParNext c.par c.slot, slot := c.slot + 1, xn := addi c.xn 1, xa := addi c.xa 64,
    e0 := c.f0, e1 := c.f1 }
  if scmpi .ne .b c1.xn 0 then xTop c1 else (.bar, c1)

/-! ### Transitions -/

/-- An element of an index pair (a 32-bit word `y`): the next element, keeping the word;
after the last the state `n` of the pair's two words. -/
@[expose]
def ldNext (d : D) (y : BitVec 64) (n : BitVec 64 → BitVec 64 → D) : D :=
  if d.el + 1 < 2 then { d with el := d.el + 1, ac := [.bits 32 y] } else n d.w0 y

/-- An index pair's element: a 32-bit word continues, another value ends the machine, bytes that
do not rebuild fault. -/
@[expose]
def ncPair (e : Event) (d : D) (n : BitVec 64 → BitVec 64 → D) : Option (Option D) :=
  match e.kind with
  | .nc _ bs =>
    match rebuild 3 bs with
    | .ok (.bits 32 y) => some (some (ldNext d y n))
    | .ok _ => some none
    | .error _ => none
  | _ => none

/-- An element of a coordinate pair's store. -/
@[expose]
def stNext (d n : D) : D := if d.el + 1 < 2 then { d with el := d.el + 1, ac := [] } else n

/-- A poll: on success the site `s`, else the poll again. -/
@[expose]
def poll (e : Event) (d : D) (s : IxSite) : Option (Option D) :=
  match e.kind with
  | .wait _ _ ok _ _ => some (some (if ok then { d with site := s } else d))
  | _ => none

/-- A shuffle: the received word `r` (any value) goes to the successor `f r`. -/
@[expose]
def shflNext (e : Event) (f : Value → D) : Option (Option D) :=
  match e.kind with
  | .shfl _ _ _ _ r _ => some (some (f r))
  | _ => none

/-- A length load: a 32-bit word continues to `f`. -/
@[expose]
def lenNext (e : Event) (f : BitVec 64 → D) : Option (Option D) :=
  match e.kind with
  | .nc _ bs => ncWordNext f bs
  | _ => none

/-- After a coordinate pair: the validity byte on lanes `0 mod 4`, else the arrival. -/
@[expose, irreducible] def afterSt (L : Launch) (g : Nat) (b a : IxSite) : IxSite :=
  if ixSkipB L g then a else b

/-- **The successor after event `e`.** -/
@[expose]
def succ (P : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match d.site with
  | .lenA => lenNext e fun x => ofC (ixAfterA P { d.c with l0 := x })
  | .lenB => lenNext e fun x => ofC (ixLens { d.c with l1 := x })
  | .pre => ncPair e d fun y0 y1 => ofC (afterPre P L g { d.c with m0 := y0, m1 := y1 })
  | .pf => ncPair e d fun y0 y1 => ofC (.wA, { d.c with n0 := y0, n1 := y1 })
  | .wA => poll e d .sA1
  | .sA1 => shflNext e fun r => { d with site := .sA2, c := { d.c with rv1 := r } }
  | .sA2 => shflNext e fun r => { d with site := .stA, c := { d.c with rv2 := r } }
  | .stA => some (some (stNext d (ofC (afterSt L g .bA .arrA, d.c))))
  | .bA => some (some { d with site := .arrA })
  | .arrA => some (some (ofC (mainEnd d.c)))
  | .xpre => ncPair e d fun y0 y1 => ofC (afterXpre L g { d.c with e0 := y0, e1 := y1 })
  | .xpf => ncPair e d fun y0 y1 => ofC (.wB, { d.c with f0 := y0, f1 := y1 })
  | .wB => poll e d .sB1
  | .sB1 => shflNext e fun r => { d with site := .sB2, c := { d.c with rv1 := r } }
  | .sB2 => shflNext e fun r => { d with site := .stB, c := { d.c with rv2 := r } }
  | .stB => some (some (stNext d (ofC (afterSt L g .bB .arrB, d.c))))
  | .bB => some (some { d with site := .arrB })
  | .arrB => some (some (ofC (xEnd d.c)))
  | .bar => some (some { d with site := .exit })
  | .exit => none

/-- The index warp's site predicate and event successor. -/
@[expose, reducible]
def sites (P : Params) (L : Launch) (g : Nat) :
    V5.SiteMachine .deferred kernel Assumptions.all L g where
  D := D
  init := ofC (ixFirst P L g)
  pc := (·.site.pc)
  sub := (·.el)
  acc := D.acc
  AtD d t := t.pc = d.site.pc ∧ t.sub = d.el ∧ t.acc = d.acc ∧ t.fault = none ∧
    Holds t.regs (ixFacts P L g d.c d.site)
  atD_pc h := h.1
  atD_fault h := h.2.2.2.1
  guardOk d := V5.Cert.SiteGuardTrue (ixFacts P L g d.c d.site)
  guardOk_sound ha hg := V5.guardHolds_of_facts ha.2.2.2.2 hg
  inv d := d.el < d.site.elems
  next := succ P L g

/-- Every firing of this site's instruction satisfies the event property. -/
@[expose]
def SiteFires (P : Params) (L : Launch) (g : Nat) (d : D) (Q : Event → Prop) : Prop :=
  ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState},
    (sites P L g).AtD d t → (sites P L g).inv d → kernel.code[d.site.pc]? = some ins →
    Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o → Q e

theorem shflNext_some {e : Event} {f : Value → D} {a : D}
    (h : shflNext e f = some (some a)) : ∃ r, a = f r := by
  unfold shflNext at h
  split at h
  · rename_i r
    exact ⟨_, (Option.some.inj (Option.some.inj h)).symm⟩
  · cases h

/-- A step of an index pair's load: a 32-bit word's `ldNext`. -/
theorem ncPair_some {e : Event} {d d' : D} {n : BitVec 64 → BitVec 64 → D}
    (h : ncPair e d n = some (some d')) : ∃ y, d' = ldNext d y n := by
  unfold ncPair at h
  split at h
  · rename_i a bs hk
    split at h
    · rename_i y hy
      exact ⟨y, (Option.some.inj (Option.some.inj h)).symm⟩
    · cases h
    · cases h
  · cases h

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's block heads: the divisions by the page size

The code between a block's next-pair load and the wait on the slot (pcs 2430-2445 of the main
loop, 2518-2533 of the extra loop) divides the lane's two index words by the page size
(`div.u32`: `%r589`, `%r592`; `%r627`, `%r630`) and keeps their remainders. As a UB-tolerant
segment it lands with the quotients and remainders in the facts (`ixPairs`) when the page size is
nonzero, and the thread is dead otherwise (`divIndexWords`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

/-- No assumption has a local rule for one of the head's integer instructions. -/
theorem div_hL {pc : Nat} {i : IntInstr} (h1 : pc ∉ paramAdds) (h2 : pc ∉ prefetchTensorMapSites)
    (h3 : pc ∉ Assumptions.sharedBitsSites)
    (hp : ∀ t : TState, t.pc = pc → Assumptions.peerPackRule t (.int i) = none) :
    ∀ (t : TState), t.pc = pc → ∀ a ∈ asms, a.localRule L g t (.int i) = none :=
  fun t ht a ha => asms_localRule_int (by rw [ht]; exact h1) (by rw [ht]; exact h2)
    (by rw [ht]; exact h3) (hp t ht) a ha

/-- A bit-pattern read uses the received value's word whenever the read succeeds. -/
private theorem readWord32 {t : TState} {r : Nat} {v : Value} {x : BitVec 64}
    (hreg : t.regs r = some v) (h : readBits L g t 32 (.reg r) = .ok x) :
    x = truncBits 32 (rvw v) := by
  simp only [readBits, readReg, hreg] at h
  cases v <;> simp [rvw, bind, Except.bind, pure, Except.pure] at h ⊢
  all_goals first
    | exact h.symm
    | split at h <;> simp_all [throw, throwThe, MonadExceptOf.throw]

/-- OR the bit patterns of two register values and continue the path after a successful read. -/
theorem orReceived {pc d a r b : Nat} {va vr : Value} {F G : List (Nat × Value)}
    (hc : kernel.code[pc]? =
      some ⟨none, .int ⟨.or, .int .b 32, false, [some d], [.reg a, .reg r]⟩⟩)
    (ha : (a, va) ∈ F) (hr : (r, vr) ∈ F) (hd : ∀ q ∈ F, q.1 ≠ d)
    (hL : ∀ (t : TState), t.pc = pc → ∀ as ∈ Assumptions.all,
      as.localRule L g t (.int ⟨.or, .int .b 32, false, [some d], [.reg a, .reg r]⟩) = none)
    (h : SegU kernel Assumptions.all L g (pc + 1)
      ((d, .bits 32 (or32 (rvw va) (rvw vr))) :: F) b G) :
    SegU kernel Assumptions.all L g pc F b G := by
  intro t ht
  let op : Op := .int ⟨.or, .int .b 32, false, [some d], [.reg a, .reg r]⟩
  have hstep := V5.Step.localStep_or_dead (A := Assumptions.all) (L := L) (g := g)
    hc ht.1 ht.2.2.2.1 rfl
  change (match execLocalA Assumptions.all L g t op with
    | .ok u => Tau kernel Assumptions.all L g t u
    | .error _ => V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t)
    at hstep
  rw [V5.Core.execLocalA_of_noSeg_noRule (asms_segment_free L g t) (hL t ht.1)] at hstep
  change (match execInt L g t ⟨.or, .int .b 32, false, [some d], [.reg a, .reg r]⟩ with
    | .ok u => Tau kernel Assumptions.all L g t u
    | .error _ => V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) t)
    at hstep
  simp only [execInt, DType.width] at hstep
  cases hxa : readBits L g t 32 (.reg a) with
  | error f =>
    exact .inr (show V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all)
      (L := L) (g := g) t by simpa [hxa, bind, Except.bind] using hstep)
  | ok xa =>
    cases hxr : readBits L g t 32 (.reg r) with
    | error f =>
      exact .inr (show V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all)
        (L := L) (g := g) t by simpa [hxa, hxr, bind, Except.bind] using hstep)
    | ok xr =>
      have hxa' := readWord32 (holds_mem ht.2.2.2.2 ha) hxa
      have hxr' := readWord32 (holds_mem ht.2.2.2.2 hr) hxr
      have hτ : Tau kernel Assumptions.all L g t
          (PTX.next (setReg t d (.bits 32 (or32 (rvw va) (rvw vr))))) := by
        simpa [hxa, hxr, hxa', hxr', bind, Except.bind, pure, Except.pure, or32, r32]
          using hstep
      have hu := h _ (At.set ht hd)
      rcases hu with ⟨u, hlocal, hAt⟩ | hdead
      · exact .inl ⟨u, Relation.ReflTransGen.trans (.single hτ) hlocal, hAt⟩
      · exact .inr (V5.Core.Machine.dead_of_tau hτ hdead)


/-- Divide two index words, with a fault if the 32-bit divisor is zero. -/
theorem divIndexWords {pc d a r b : Nat} {x y : BitVec 64} {F G : List (Nat × Value)}
    (hc : kernel.code[pc]? =
      some ⟨none, .int ⟨.div, .int .u 32, false, [some d], [.reg a, .reg r]⟩⟩)
    (ha : (a, .bits 32 x) ∈ F) (hr : (r, .bits 32 y) ∈ F) (hd : ∀ q ∈ F, q.1 ≠ d)
    (hL : ∀ (t : TState), t.pc = pc → ∀ as ∈ Assumptions.all,
      as.localRule L g t (.int ⟨.div, .int .u 32, false, [some d], [.reg a, .reg r]⟩) = none)
    (h : (r32 y).toNat % 4294967296 ≠ 0 →
      SegU kernel Assumptions.all L g (pc + 1) ((d, .bits 32 (divu32 x y)) :: F) b G) :
    SegU kernel Assumptions.all L g pc F b G := by
  intro t ht
  let i : IntInstr := ⟨.div, .int .u 32, false, [some d], [.reg a, .reg r]⟩
  have hstep := V5.Step.localStep_or_dead (A := Assumptions.all) (L := L) (g := g)
    hc ht.1 ht.2.2.2.1 rfl
  change (match execLocalA Assumptions.all L g t (.int i) with
    | .ok u => Tau kernel Assumptions.all L g t u
    | .error _ => V5.UbEnd kernel Assumptions.all L g t) at hstep
  rw [V5.Core.execLocalA_of_noSeg_noRule (asms_segment_free L g t) (hL t ht.1)] at hstep
  change (match execInt L g t i with
    | .ok u => Tau kernel Assumptions.all L g t u
    | .error _ => V5.UbEnd kernel Assumptions.all L g t) at hstep
  have hx := holds_mem ht.2.2.2.2 ha
  have hy := holds_mem ht.2.2.2.2 hr
  have hiu (z : BitVec 64) : intOf .u 32 z = ((z.toNat : Int) % 4294967296) := by
    simp only [intOf]
    split <;> first | omega | simp_all
  have hnn (z : Nat) : ¬ ((z : Int) % 4294967296 < 0) := by omega
  by_cases hz : (r32 y).toNat % 4294967296 = 0
  · have hz0 : intOf .u 32 (truncBits 32 y) = 0 := by
      rw [hiu]
      unfold r32 at hz
      omega
    exact .inr (show V5.UbEnd kernel Assumptions.all L g t by
      simpa [i, execInt, intResult, intDiv, readBits, readReg, hx, hy, hz0,
        bind, Except.bind, pure, Except.pure, DType.intLanes?, DType.width,
        throw, throwThe, MonadExceptOf.throw] using hstep)
  · have hz0 : ((truncBits 32 y).toNat : Int) % 4294967296 ≠ 0 := by
      intro h0
      apply hz
      unfold r32
      omega
    have hτ : Tau kernel Assumptions.all L g t
        (PTX.next (setReg t d (.bits 32 (divu32 x y)))) := by
      simpa [i, execInt, intResult, intDiv, readBits, readReg, hx, hy, hiu, hz0, hnn, bind,
        Except.bind, pure, Except.pure, DType.intLanes?, DType.width, divu32, r32] using hstep
    rcases h hz _ (At.set ht hd) with ⟨u, hlocal, hAt⟩ | hdead
    · exact .inl ⟨u, Relation.ReflTransGen.trans (.single hτ) hlocal, hAt⟩
    · exact .inr (V5.Core.Machine.dead_of_tau hτ hdead)


/-- **The main loop's block head** (pcs 2432–2445): the quotients and remainders of the pair's
words by the page size, the position below the length. -/
theorem ixu_head (c : IxCtl) :
    SegU kernel Assumptions.all L g 2432 (factsFrom (ixLive 2432) (ixVal P L g c)) 2446
      (factsFrom (ixLive 2446) (ixVal P L g c)) := by
  refine divIndexWords (F := factsFrom (ixLive 2432) (ixVal P L g c))
    (G := factsFrom (ixLive 2446) (ixVal P L g c)) (d := 589)
    (a := 2974) (r := 497) (x := c.m0) (y := pw P.page)
    (mla_code% 2432) (mem_factsFrom_eq (by decide +kernel) rfl)
    (mem_factsFrom_eq (by decide +kernel) rfl)
    (not_mem_factsFrom (by decide +kernel))
    (div_hL (by decide) (by decide) (by decide)
      (fun t ht => Assumptions.peerPackRule_of_none (by rw [ht]; rfl))) (h := fun _ => ?_)
  refine SegU.comp (b := 2435) (G := factsFrom (ixLive 2435) (ixVal P L g c)) (by ix_seg) ?_
  refine divIndexWords (F := factsFrom (ixLive 2435) (ixVal P L g c))
    (G := factsFrom (ixLive 2446) (ixVal P L g c)) (d := 592)
    (a := 2973) (r := 497) (x := c.m1) (y := pw P.page)
    (mla_code% 2435) (mem_factsFrom_eq (by decide +kernel) rfl)
    (mem_factsFrom_eq (by decide +kernel) rfl)
    (not_mem_factsFrom (by decide +kernel))
    (div_hL (by decide) (by decide) (by decide)
      (fun t ht => Assumptions.peerPackRule_of_none (by rw [ht]; rfl))) (h := fun _ => ?_)
  ix_seg

/-- **The extra loop's block head** (pcs 2520–2533). -/
theorem ixu_xhead (c : IxCtl) :
    SegU kernel Assumptions.all L g 2520 (factsFrom (ixLive 2520) (ixVal P L g c)) 2534
      (factsFrom (ixLive 2534) (ixVal P L g c)) := by
  refine divIndexWords (F := factsFrom (ixLive 2520) (ixVal P L g c))
    (G := factsFrom (ixLive 2534) (ixVal P L g c)) (d := 627)
    (a := 2982) (r := 502) (x := c.e0) (y := pw P.extraPage)
    (mla_code% 2520) (mem_factsFrom_eq (by decide +kernel) rfl)
    (mem_factsFrom_eq (by decide +kernel) rfl)
    (not_mem_factsFrom (by decide +kernel))
    (div_hL (by decide) (by decide) (by decide)
      (fun t ht => Assumptions.peerPackRule_of_none (by rw [ht]; rfl))) (h := fun _ => ?_)
  refine SegU.comp (b := 2523) (G := factsFrom (ixLive 2523) (ixVal P L g c)) (by ix_seg) ?_
  refine divIndexWords (F := factsFrom (ixLive 2523) (ixVal P L g c))
    (G := factsFrom (ixLive 2534) (ixVal P L g c)) (d := 630)
    (a := 2981) (r := 502) (x := c.e1) (y := pw P.extraPage)
    (mla_code% 2523) (mem_factsFrom_eq (by decide +kernel) rfl)
    (mem_factsFrom_eq (by decide +kernel) rfl)
    (not_mem_factsFrom (by decide +kernel))
    (div_hL (by decide) (by decide) (by decide)
      (fun t ht => Assumptions.peerPackRule_of_none (by rw [ht]; rfl))) (h := fun _ => ?_)
  ix_seg

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's stored coordinates and validity bits: the values after the wait

After the wait on the slot (pcs 2449-2463 of the main loop, 2537-2552 of the extra loop) the code
tests the pair's words and positions (`setp`, `and.pred`), `selp`s each coordinate word, the
pair's `mad` or `-1`, on the test, and each validity bit (1 or 2) on the same test; the bits are
`or`ed, shifted to the lane's place in its quad and `cvt`ed to a byte's word: the facts name the two
stored registers (`%r600`, `%r604`; `%r638`, `%r643`) and the two words the shuffles send
(`ixPairs`, `ixQuad`). A `selp` on a symbolic predicate uses `selpRiSeg` or
`selpFirstSeg`: the stretch is cut at each `selp` of a tracked word, the predicate being an
explicit fact. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

set_option hygiene false in
/-- A register is not among a list of explicit facts and the table's. -/
macro "ix_hd" : tactic => `(tactic| (
  simp only [List.forall_mem_cons]
  constructorm* _ ∧ _ <;>
    first | (refine not_mem_factsFrom ?_; decide +kernel) | (simp; done)))

/-- The side condition that no assumption has a local rule for the instruction. -/
macro "ix_hL" : term => `(div_hL (by decide) (by decide) (by decide)
  (fun t ht => Assumptions.peerPackRule_of_none (by rw [ht]; rfl)))

private theorem selpFirstSeg {pc d p : Nat} {a : Opnd} {x : BitVec 64} {b : Int} {c : Bool}
    {F : List (Nat × Value)}
    (hc : kernel.code[pc]? =
      some ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [a, .imm b, .reg p]⟩⟩)
    (hl : (Op.int ⟨.selp, .int .b 32, false, [some d], [a, .imm b, .reg p]⟩).isLocal = true)
    (ha : ∀ t, At t pc F → readValue L g t 32 a = .ok (w32 x))
    (hp : (p, Value.pred c) ∈ F) (hd : ∀ q ∈ F, q.1 ≠ d)
    (hL : ∀ (t : TState), t.pc = pc → ∀ as ∈ Assumptions.all,
      as.localRule L g t (.int ⟨.selp, .int .b 32, false, [some d],
        [a, .imm b, .reg p]⟩) = none) :
    Seg kernel Assumptions.all L g 1 pc F (pc + 1)
      ((d, w32 (sel c x (i32 b))) :: F) := by
  intro t ht
  let u := PTX.next (setReg t d (w32 (sel c x (i32 b))))
  have step : Tau kernel Assumptions.all L g t u := by
    apply V5.Core.out_tau ht.2.2.2.1 (ht.1 ▸ hc) rfl hl
    rw [V5.Core.execLocalA_of_noSeg_noRule (asms_segment_free L g t) (hL t ht.1)]
    have hExec := V5.Step.execLocal_selp_of (L := L) (g := g)
      (ty := .int .b 32) (d := d) (a := a) (b := .imm b)
      (va := w32 x) (vb := w32 (i32 b)) (holds_mem ht.2.2.2.2 hp)
      (ha t ht) rfl rfl rfl
    cases c <;> simpa [u, sel] using hExec
  change out kernel Assumptions.all L g t = .tau u at step
  exact ⟨u, by simp [V5.Core.run, V5.Core.tauStep, step], At.set ht hd⟩

/-- `selp.b32 d, a, b, p` of two immediates on a predicate fact. -/
theorem selpIi {pc d p : Nat} {a b : Int} {c : Bool} {F : List (Nat × Value)}
    (hc : kernel.code[pc]? =
      some ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [.imm a, .imm b, .reg p]⟩⟩)
    (hp : (p, Value.pred c) ∈ F) (hd : ∀ q ∈ F, q.1 ≠ d)
    (hL : ∀ (t : TState), t.pc = pc → ∀ as ∈ Assumptions.all,
      as.localRule L g t (.int ⟨.selp, .int .b 32, false, [some d],
        [.imm a, .imm b, .reg p]⟩) = none) :
    SegU kernel Assumptions.all L g pc F (pc + 1) ((d, w32 (sel c (i32 a) (i32 b))) :: F) :=
  SegU.of_seg (selpFirstSeg hc rfl (x := i32 a) (fun _ _ => rfl) hp hd hL)

private theorem selpRiSeg {pc d a p : Nat} {x : BitVec 64} {b : Int} {c : Bool}
    {F : List (Nat × Value)}
    (hc : kernel.code[pc]? =
      some ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [.reg a, .imm b, .reg p]⟩⟩)
    (ha : (a, Value.bits 32 x) ∈ F) (hp : (p, Value.pred c) ∈ F) (hd : ∀ q ∈ F, q.1 ≠ d)
    (hL : ∀ (t : TState), t.pc = pc → ∀ as ∈ Assumptions.all,
      as.localRule L g t (.int ⟨.selp, .int .b 32, false, [some d],
        [.reg a, .imm b, .reg p]⟩) = none) :
    Seg kernel Assumptions.all L g 1 pc F (pc + 1)
      ((d, w32 (sel c x (i32 b))) :: F) :=
  selpFirstSeg hc rfl (fun _ ht => V5.Step.readValue_reg (holds_mem ht.2.2.2.2 ha)) hp hd hL

/-- `selp.b32 d, a, b, p` of a register fact and an immediate on a predicate fact. -/
theorem selpRi {pc d a p : Nat} {x : BitVec 64} {b : Int} {c : Bool} {F : List (Nat × Value)}
    (hc : kernel.code[pc]? =
      some ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [.reg a, .imm b, .reg p]⟩⟩)
    (ha : (a, Value.bits 32 x) ∈ F) (hp : (p, Value.pred c) ∈ F) (hd : ∀ q ∈ F, q.1 ≠ d)
    (hL : ∀ (t : TState), t.pc = pc → ∀ as ∈ Assumptions.all,
      as.localRule L g t (.int ⟨.selp, .int .b 32, false, [some d],
        [.reg a, .imm b, .reg p]⟩) = none) :
    SegU kernel Assumptions.all L g pc F (pc + 1) ((d, w32 (sel c x (i32 b))) :: F) :=
  SegU.of_seg (selpRiSeg hc ha hp hd hL)

/-- **The main loop's stored coordinates and validity bits** (pcs 2449–2463). -/
theorem ixu_val (c : IxCtl) :
    SegU kernel Assumptions.all L g 2449 (ixFacts P L g c .wA) 2464 (ixFacts P L g c .sA1) := by
  refine SegU.comp (b := 2452) (G := (Regs.ixMain0Valid, .pred (okM0 c)) ::
    factsFrom (ixLive 2452) (ixVal P L g c)) (by ix_seg) ?_
  refine SegU.comp (b := 2453) (G := (598, w32 (sel (okM0 c) (i32 1) (i32 0))) ::
    (Regs.ixMain0Valid, .pred (okM0 c)) :: factsFrom (ixLive 2452) (ixVal P L g c))
    (selpIi (mla_code% 2452) (by simp) (by ix_hd) ix_hL) ?_
  refine SegU.comp (b := 2454) (G := (599, w32 (mad32 (divu32 c.m0 (pw P.page))
    (ixDiv528 (pw P.blockStride))
    (sub32 c.m0 (mul32 (divu32 c.m0 (pw P.page)) (pw P.page))))) ::
    (Regs.ixMain0Valid, .pred (okM0 c)) :: factsFrom (ixLive 2454) (ixVal P L g c)) (by ix_seg) ?_
  refine SegU.comp (b := 2455) (G := (600, w32 (ixCoord c.m0 (pw P.page)
    (ixDiv528 (pw P.blockStride)) (okM0 c))) ::
    (599, w32 (mad32 (divu32 c.m0 (pw P.page)) (ixDiv528 (pw P.blockStride))
    (sub32 c.m0 (mul32 (divu32 c.m0 (pw P.page)) (pw P.page))))) ::
    (Regs.ixMain0Valid, .pred (okM0 c)) :: factsFrom (ixLive 2454) (ixVal P L g c))
    (selpRi (mla_code% 2454) (by simp) (by simp) (by ix_hd) ix_hL) ?_
  refine SegU.comp (b := 2458) (G := (Regs.ixMain1Valid, .pred (okM1 c)) ::
    factsFrom (ixLive 2458) (ixVal P L g c)) (by ix_seg) ?_
  refine SegU.comp (b := 2459) (G := (601, w32 (sel (okM1 c) (i32 2) (i32 0))) ::
    (Regs.ixMain1Valid, .pred (okM1 c)) :: factsFrom (ixLive 2458) (ixVal P L g c))
    (selpIi (mla_code% 2458) (by simp) (by ix_hd) ix_hL) ?_
  refine SegU.comp (b := 2461) (G := (603, w32 (mad32 (divu32 c.m1 (pw P.page))
    (ixDiv528 (pw P.blockStride))
    (sub32 c.m1 (mul32 (divu32 c.m1 (pw P.page)) (pw P.page))))) ::
    (Regs.ixMain1Valid, .pred (okM1 c)) :: factsFrom (ixLive 2461) (ixVal P L g c)) (by ix_seg) ?_
  refine SegU.comp (b := 2462) (G := (604, w32 (ixCoord c.m1 (pw P.page)
    (ixDiv528 (pw P.blockStride)) (okM1 c))) ::
    (603, w32 (mad32 (divu32 c.m1 (pw P.page)) (ixDiv528 (pw P.blockStride))
    (sub32 c.m1 (mul32 (divu32 c.m1 (pw P.page)) (pw P.page))))) ::
    (Regs.ixMain1Valid, .pred (okM1 c)) :: factsFrom (ixLive 2461) (ixVal P L g c))
    (selpRi (mla_code% 2461) (by simp) (by simp) (by ix_hd) ix_hL) ?_
  ix_seg

/-- **The extra loop's stored coordinates and validity bits** (pcs 2537–2552). -/
theorem ixu_xval (c : IxCtl) :
    SegU kernel Assumptions.all L g 2537 (ixFacts P L g c .wB) 2553 (ixFacts P L g c .sB1) := by
  refine SegU.comp (b := 2540) (G := (Regs.ixExtra0Valid, .pred (okE0 c)) ::
    factsFrom (ixLive 2540) (ixVal P L g c)) (by ix_seg) ?_
  refine SegU.comp (b := 2541) (G := (636, w32 (sel (okE0 c) (i32 1) (i32 0))) ::
    (Regs.ixExtra0Valid, .pred (okE0 c)) :: factsFrom (ixLive 2540) (ixVal P L g c))
    (selpIi (mla_code% 2540) (by simp) (by ix_hd) ix_hL) ?_
  refine SegU.comp (b := 2542) (G := (637, w32 (mad32 (divu32 c.e0 (pw P.extraPage))
    (ixDiv528 (pw P.extraBlockStride))
    (sub32 c.e0 (mul32 (divu32 c.e0 (pw P.extraPage)) (pw P.extraPage))))) ::
    (Regs.ixExtra0Valid, .pred (okE0 c)) :: factsFrom (ixLive 2542) (ixVal P L g c)) (by ix_seg) ?_
  refine SegU.comp (b := 2543) (G := (638, w32 (ixCoord c.e0 (pw P.extraPage)
    (ixDiv528 (pw P.extraBlockStride)) (okE0 c))) ::
    (637, w32 (mad32 (divu32 c.e0 (pw P.extraPage)) (ixDiv528 (pw P.extraBlockStride))
    (sub32 c.e0 (mul32 (divu32 c.e0 (pw P.extraPage)) (pw P.extraPage))))) ::
    (Regs.ixExtra0Valid, .pred (okE0 c)) :: factsFrom (ixLive 2542) (ixVal P L g c))
    (selpRi (mla_code% 2542) (by simp) (by simp) (by ix_hd) ix_hL) ?_
  refine SegU.comp (b := 2547) (G := (Regs.ixExtra1Valid, .pred (okE1 c)) ::
    factsFrom (ixLive 2547) (ixVal P L g c)) (by ix_seg) ?_
  refine SegU.comp (b := 2548) (G := (640, w32 (sel (okE1 c) (i32 2) (i32 0))) ::
    (Regs.ixExtra1Valid, .pred (okE1 c)) :: factsFrom (ixLive 2547) (ixVal P L g c))
    (selpIi (mla_code% 2547) (by simp) (by ix_hd) ix_hL) ?_
  refine SegU.comp (b := 2550) (G := (642, w32 (mad32 (divu32 c.e1 (pw P.extraPage))
    (ixDiv528 (pw P.extraBlockStride))
    (sub32 c.e1 (mul32 (divu32 c.e1 (pw P.extraPage)) (pw P.extraPage))))) ::
    (Regs.ixExtra1Valid, .pred (okE1 c)) :: factsFrom (ixLive 2550) (ixVal P L g c)) (by ix_seg) ?_
  refine SegU.comp (b := 2551) (G := (643, w32 (ixCoord c.e1 (pw P.extraPage)
    (ixDiv528 (pw P.extraBlockStride)) (okE1 c))) ::
    (642, w32 (mad32 (divu32 c.e1 (pw P.extraPage)) (ixDiv528 (pw P.extraBlockStride))
    (sub32 c.e1 (mul32 (divu32 c.e1 (pw P.extraPage)) (pw P.extraPage))))) ::
    (Regs.ixExtra1Valid, .pred (okE1 c)) :: factsFrom (ixLive 2550) (ixVal P L g c))
    (selpRi (mla_code% 2550) (by simp) (by simp) (by ix_hd) ix_hL) ?_
  ix_seg

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

end

section

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

section

public section

/-! # The index warp's ledger classes

The definitions of `Index/Ledger.lean` apart from its step facts (the glued machine's classes
`Cls` import only these): the mbarrier arrivals and successful polls on each object, the
named-barrier arrivals, the shared stores and undefined behaviour, each at a pc of the role's
code (`inRole`, pcs 2332–2586). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof

noncomputable section

/-- The event classes of the index warp's ledger. -/
inductive Cnt where
  /-- mbarrier arrivals on an object. -/
  | arrive (l : Loc)
  /-- Successful polls of an object. -/
  | acq (l : Loc)
  /-- Named-barrier arrivals on an id. -/
  | bar (id : Nat)
  /-- Memory stores (the coordinate pairs and validity bytes). -/
  | st
  /-- Undefined behaviour. -/
  | ub
  deriving DecidableEq, Repr

/-- An event at a pc of the index code. -/
@[expose]
def inRole (e : Event) : Bool := decide (2332 ≤ e.pc ∧ e.pc ≤ 2586)

/-- The class of an event's kind, if any (a failed poll, a load and a shuffle are in none). -/
@[expose]
def kindOf (e : Event) : Option Cnt :=
  match e.kind with
  | .arrive m .. => some (.arrive m)
  | .wait m _ true .. => some (.acq m)
  | .bar i .. => some (.bar i)
  | .wr .. => some .st
  | .ub _ => some .ub
  | _ => none

/-- **An event's classes**: the class of its kind, when it is at a pc of the index code. -/
@[expose]
def cls (c : Cnt) (e : Event) : Bool := inRole e && decide (kindOf e = some c)

/-- No class holds an event at a pc outside the index code. -/
theorem cls_outside {e : Event} (h : inRole e = false) (c : Cnt) : cls c e = false := by
  simp [cls, h]


end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's stores per block

A block of either loop stores the lane's coordinate pair (two stores, `stA`/`stB`) and, on lanes
`0 mod 4`, the validity byte (`bA`/`bB`). `StEq`: the class `st` of the counts is `(2 + sgB) i`
for the `i` finished blocks, plus the stores `stDone` of the state's own block; `sgB` is `1` on
the lanes that store the byte. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- The validity byte's stores of the lane in a block: one on lanes `0 mod 4`. -/
@[expose]
def sgB (L : Launch) (g : Nat) : Nat := if ixSkipB L g then 0 else 1

/-- The stores of the state's own block made before the state. -/
@[expose]
def stDone (L : Launch) (g : Nat) : IxSite → Nat → Nat
  | .stA, el | .stB, el => el
  | .bA, _ | .bB, _ => 2
  | .arrA, _ | .arrB, _ => 2 + sgB L g
  | _, _ => 0

/-- **The stores of the state**: `i` finished blocks and the state's own, with the element
below the site's and the byte sites only on the lanes that store the byte. -/
@[expose]
def StEq (L : Launch) (g : Nat) (d : D) (n : Cnt → Nat) (i : Nat) : Prop :=
  n .st = (2 + sgB L g) * i + stDone L g d.site d.el ∧ d.el < d.site.elems ∧
    ((d.site = .bA ∨ d.site = .bB) → ixSkipB L g = false)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The validity byte's stores of a lane are those of its thread index

A lane stores the validity byte of its quad once per block, on lanes `0 mod 4` only. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0}

/-- The validity byte's stores of a lane per block: one on lanes `0 mod 4`. -/
theorem sgB_tid (hp : Pre P L m) (g : Nat) :
    Index.sgB L g = if (L.tidOf g).x % 4 = 0 then 1 else 0 := by
  have ht := tidOf_lt hp g
  unfold Index.sgB ixSkipB
  rw [show (3 : Int) = ((2 ^ 2 - 1 : Nat) : Int) from rfl, show tw L g = W (tidOf L g) from rfl,
    andi_W_low ht (by norm_num), scmpi_ne_b_W (by omega) (by norm_num) (by norm_num)]
  simp only [tidOf, Int.toNat_zero, ne_eq]
  by_cases h : (L.tidOf g).x % 4 = 0 <;> simp [h]

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

end

section

public section

/-! # The index warp's events by state: the table

The event a state of the index warp fires is the event of its site (`Ev`): the `.nc` loads of
the two lengths and of the index pairs (an element `el` of a pair at its address register's
word: `ixAddr0`, `ixAddr1` for the first pairs, the table's `aptr` and `ixXad xa` for the next
ones), per block the poll of `valid_coord_free[slot]`
(`freeW`) with the parity word of the ring's parity (`ixParW`), the two butterfly shuffles, the
two elements of the lane's coordinate pair at `pairW + 221728 + 4 el` (`pairW`: the lane's row
`8 lane` of slot `slot` at `256 slot` above the shared base), the validity byte of lanes
`0 mod 4` at `byteW + 221696` (`byteW`: the slot's 8 bytes, byte `lane / 4`), the arrival
(count 1, no bytes) on `valid_coord_ready[slot]` (`readyW`), named barrier 12 of the whole CTA
(384 threads, so the event names no count) and the exit. An address- or data-reading event may
instead fault (`ub`). The obligations are `Shape.lean`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- The shared words of the slot's mbarriers (`%r585`/`%r623`, `%r614`/`%r653`) and of the
stores (`%r612`/`%r651`, `%r613`/`%r652`). -/
abbrev freeW (L : Launch) (c : IxCtl) : BitVec 64 := addi (ixSlotB L c.slot) 222872
abbrev readyW (L : Launch) (c : IxCtl) : BitVec 64 := addi (ixSlotB L c.slot) 222840
abbrev pairW (L : Launch) (g : Nat) (c : IxCtl) : BitVec 64 :=
  add32 (ixRowB L g) (shl (ixSlotW c.slot) 8)
abbrev byteW (L : Launch) (g : Nat) (c : IxCtl) : BitVec 64 :=
  add32 (ixSlotB L c.slot) (shru (ixLane L g) 2)

/-- A `.nc` load, or undefined behaviour. -/
@[expose]
def NcEv (e : Event) : Prop := (∃ a bs, e.kind = .nc a bs) ∨ ∃ f, e.kind = .ub f

/-- A `.nc` read of element `el` (4 bytes) of the access at the global word `x`, or undefined
behaviour. -/
@[expose]
def NcAt (x : BitVec 64) (el : Nat) (e : Event) : Prop :=
  (∃ a bs, e.kind = .nc a bs ∧
    a.loc = (⟨.global, 0, (truncBits 64 x + BitVec.ofInt 64 0).toNat⟩ : Loc).at (4 * el) ∧
      a.size = 4) ∨ ∃ f, e.kind = .ub f

attribute [simp] NcAt

/-- A poll of the word `x` with the parity of the word `q`, or undefined behaviour. -/
@[expose]
def PollEv (L : Launch) (g : Nat) (x q : BitVec 64) (e : Event) : Prop :=
  (∃ ok, e.kind = .wait (smLoc L g x 0) ((truncBits 32 q).toNat % 2) ok true .cta) ∨
    ∃ f, e.kind = .ub f

/-- A butterfly shuffle, or undefined behaviour. -/
@[expose]
def ShflEv (e : Event) : Prop :=
  (∃ a b c r ok, e.kind = .shfl .bfly a b c r ok) ∨ ∃ f, e.kind = .ub f

/-- An `n`-byte write at `j` bytes above the word `x` plus `off`, or undefined behaviour. -/
@[expose]
def StoreEv (L : Launch) (g : Nat) (x : BitVec 64) (off : Int) (j n : Nat) (e : Event) : Prop :=
  (∃ a bs, e.kind = .wr a bs ∧ a.loc = (smLoc L g x off).at j ∧ a.size = n) ∨ ∃ f, e.kind = .ub f

/-- The event kind of each site. -/
@[expose]
def EvK (P : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  match d.site with
  | .lenA | .lenB => NcEv e
  | .pre => NcAt (ixAddr0 P L g) d.el e
  | .pf => NcAt d.c.aptr d.el e
  | .xpre => NcAt (ixAddr1 P L g) d.el e
  | .xpf => NcAt (ixXad P L g d.c.xa) d.el e
  | .wA | .wB => PollEv L g (freeW L d.c) (ixParW d.c.par) e
  | .sA1 | .sA2 | .sB1 | .sB2 => ShflEv e
  | .stA | .stB => StoreEv L g (pairW L g d.c) 221728 (4 * d.el) 4 e
  | .bA | .bB => StoreEv L g (byteW L g d.c) 221696 0 1 e
  | .arrA | .arrB => e.kind = .arrive (smLoc L g (readyW L d.c) 0) 0 1 true .cta
  | .bar => e.kind = .bar 12 none .sync
  | .exit => e.kind = .exit

/-- **The event-shape table of the index warp**: the site's pc and kind. -/
@[expose]
def Ev (P : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  e.pc = d.site.pc ∧ EvK P L g d e

/-- The parity bit of a wait: the opposite of the ring's parity. -/
theorem parW_bit (p : Bool) : (truncBits 32 (ixParW p)).toNat % 2 = if p then 0 else 1 := by
  cases p <;> decide

variable {A : List Assumption} {L : Launch} {g : Nat}

section
variable {t : TState}

/-- The effective address of a global access through a 64-bit register. -/
private theorem ixGlobalAddress {base : Nat} {off : Int} {x : BitVec 64}
    (hr : t.regs base = some (.bits 64 x)) :
    effAddr L g t .global base off =
      .ok ⟨.global, 0, (truncBits 64 x + BitVec.ofInt 64 off).toNat⟩ := by
  simp [effAddr, readBits, readReg, hr, bind, Except.bind, pure, Except.pure]

/-- The effective address of a shared access through a 32-bit register. -/
private theorem ixSharedAddress {base : Nat} {off : Int} {x : BitVec 64}
    (hr : t.regs base = some (.bits 32 x)) :
    effAddr L g t .shared base off =
      .ok ⟨.shared, g / L.block, (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat⟩ := by
  simp [effAddr, sharedEffAddr, readBits, readReg, hr, bind, Except.bind, pure, Except.pure]

/-- **A `.nc` global load through a 64-bit register reads at the register's word plus the
offset**, plus the element's offset, or faults. -/
private theorem fires_ncLoad_at {w base pc : Nat} {off : Int} {ds : List Nat} {x : BitVec 64}
    {e : Event} {o : Option TState} (hr : t.regs base = some (.bits 64 x))
    (hf : Fires pc (loadTmpl A L g t .global true w ds base off) e o) :
    (∃ a bs, e.kind = .nc a bs ∧
      a.loc = (⟨.global, 0, (truncBits 64 x + BitVec.ofInt 64 off).toNat⟩ : Loc).at
        (w / 8 * t.sub) ∧ a.size = w / 8) ∨ ∃ f, e.kind = .ub f := by
  unfold loadTmpl at hf
  rw [ixGlobalAddress hr] at hf
  simp only [bind, Except.bind, elemAcc] at hf
  split_ifs at hf
  · simp only [throw, throwThe, MonadExceptOf.throw, Fires] at hf
    exact .inr ⟨_, congrArg Event.kind hf.1⟩
  · simp only [Fires] at hf
    exact .inr ⟨_, congrArg Event.kind hf.1⟩
  · simp only [pure, Except.pure, Fires] at hf
    obtain ⟨bs, -, he, -⟩ := hf
    exact .inl ⟨_, bs, congrArg Event.kind he, rfl, rfl⟩
  · simp only [pure, Except.pure, Fires] at hf
    exact .inr ⟨_, congrArg Event.kind hf.1⟩

end

/-- A weak store through a 32-bit shared address register: a write at the register's word plus
the offset, `w / 8 * t.sub` bytes above, of `w / 8` bytes, or undefined behaviour. -/
theorem fires_store_el {t : TState} {w base pc : Nat} {off : Int} {srcs : List Opnd}
    {x : BitVec 64} {e : Event} {o : Option TState} (hr : t.regs base = some (.bits 32 x))
    (hf : Fires pc (storeTmpl L g t .shared w base off srcs) e o) :
    (∃ a bs, e.kind = .wr a bs ∧ a.loc = (smLoc L g x off).at (w / 8 * t.sub) ∧
      a.size = w / 8) ∨ ∃ f, e.kind = .ub f := by
  simp only [storeTmpl, ixSharedAddress hr, elemAcc, bind, Except.bind] at hf
  split_ifs at hf
  · simp only [throw, throwThe, MonadExceptOf.throw, Fires] at hf
    exact .inr ⟨_, congrArg Event.kind hf.1⟩
  · simp only [pure, Except.pure] at hf
    split at hf
    · simp only [Fires] at hf
      exact .inr ⟨_, congrArg Event.kind hf.1⟩
    · split at hf
      · simp only [Fires] at hf
        exact .inr ⟨_, congrArg Event.kind hf.1⟩
      · simp only [Fires] at hf
        exact .inl ⟨_, _, congrArg Event.kind hf.1, rfl, rfl⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's mbarrier words as the named objects

The shared words of the role's mbarrier registers (`Ev.lean`) are the mbarriers of the families
of `Iface/Sync.lean` in the thread's CTA (`MbarRow.loc`): per ring slot `s` the slot's
`coordFree s` (the polls) and `coordReady s` (the arrivals). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A slot's word `c` bytes above the slot's barrier base names the object at `c + 8 s`. -/
theorem smLoc_slot (hp : Pre P L m) (s : Fin 4) {c : Nat} (hc : c ≤ 222872) :
    smLoc L g (addi (ixSlotB L s) c) 0 =
      ⟨.shared, g / L.block, L.sharedBase + (c + 8 * s.val)⟩ := by
  have h3 := sharedBase_lt hp
  fin_cases s <;>
  simp only [smLoc, ixSlotB, ixSlotW, shl, addi, add32, r32, i32, sbw, truncBits,
    BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofInt, Loc.mk.injEq, true_and] <;>
  simp <;> omega

theorem free_loc (hp : Pre P L m) (c : IxCtl) :
    smLoc L g (freeW L c) 0 = MbarRow.loc L g (.coordFree c.slot) :=
  smLoc_slot hp c.slot (by decide)

theorem ready_loc (hp : Pre P L m) (c : IxCtl) :
    smLoc L g (readyW L c) 0 = MbarRow.loc L g (.coordReady c.slot) :=
  smLoc_slot hp c.slot (by decide)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's walks inside its loops

The local code between a loop's events, as control segments cut at the branches: the main loop's
head (`walk_top`, pcs 2426–2445), the end of a main block (`walk_endA`, pcs 2477–2494), the main
loop's entry after the first pair (`walk_entry`, pcs 2404–2425), and the same for the extra loop
(`walk_xtop`, `walk_endB`, `walk_xentry`). Each ends at the event its transition names; the
branch outcomes are split first, so a target is a literal site. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

theorem extraStoreBranchCode :
    kernel.code[2561]? = some ⟨some (35, false), .bra 2564 false⟩ :=
  PTX.V5.Cert.codeTable_at Paths5.path_store_49_branch_ok (i := 0) rfl

theorem extraLoopBackCode :
    kernel.code[2582]? = some ⟨some (46, false), .bra 2512 false⟩ :=
  PTX.V5.Cert.codeTable_at Paths5.path_mbarArrive_7_branch_ok (i := 16) rfl

/-! ### The main loop -/

theorem walk_topW (c : IxCtl) (h : scmp .ge .s (addi c.cnt 1) (ixNmin c.l0 c.l1) = true) :
    SegU kernel Assumptions.all L g 2426 (factsFrom (ixLive 2426) (ixVal P L g c)) 2446
      (ixFacts P L g { c with cnt := addi c.cnt 1 } .wA) := by
  ix_br 2428 19 (scmp .ge .s (addi c.cnt 1) (ixNmin c.l0 c.l1)) { c with cnt := addi c.cnt 1 }
    (mla_code% 2428)
  rw [h]
  exact SegU.comp (b := 2432) (G := factsFrom (ixLive 2432) (ixVal P L g
    { c with cnt := addi c.cnt 1 })) (by ix_seg) (ixu_head _)

theorem walk_topP (c : IxCtl) (h : scmp .ge .s (addi c.cnt 1) (ixNmin c.l0 c.l1) = false) :
    SegU kernel Assumptions.all L g 2426 (factsFrom (ixLive 2426) (ixVal P L g c)) 2429
      (ixFacts P L g { c with cnt := addi c.cnt 1 } .pf) := by
  ix_br 2428 19 (scmp .ge .s (addi c.cnt 1) (ixNmin c.l0 c.l1)) { c with cnt := addi c.cnt 1 }
    (mla_code% 2428)
  rw [h]; ix_seg

/-- **The main loop's head.** -/
theorem walk_top (c : IxCtl) :
    SegU kernel Assumptions.all L g 2426 (factsFrom (ixLive 2426) (ixVal P L g c))
      (mainTop c).1.pc (ixFacts P L g (mainTop c).2 (mainTop c).1) := by
  cases h : scmp .ge .s (addi c.cnt 1) (ixNmin c.l0 c.l1)
  · rw [show mainTop c = (.pf, { c with cnt := addi c.cnt 1 }) by
      unfold mainTop; dsimp only; rw [h]; rfl]
    exact walk_topP c h
  · rw [show mainTop c = (.wA, { c with cnt := addi c.cnt 1 }) by
      unfold mainTop; dsimp only; rw [h]; rfl]
    exact walk_topW c h

/-- The control words after a block: parity, slot and the main loop's counter. -/
abbrev endA (c : IxCtl) : IxCtl :=
  { c with
    par := ixParNext c.par c.slot, slot := c.slot + 1, neg := addi c.neg 1,
    wpos := addi c.wpos 64, aptr := addi64 c.aptr 256, m0 := c.n0, m1 := c.n1 }

/-- The ring's parity and slot after a block. The code selects on the slot's test. The checked
control path splits on slot and parity so the checkpoint can evaluate the test. -/
abbrev ring (c : IxCtl) : IxCtl :=
  { c with par := ixParNext c.par c.slot, slot := c.slot + 1 }

/-- The ring's update up to its parity's `selp` (pcs 2477–2480): the parity's test as a fact. -/
theorem ringA (c : IxCtl) :
    SegU kernel Assumptions.all L g 2477 (ixFacts P L g c .arrA) 2481
      ((Regs.ixMainPhaseFlip, .pred (ixParNext c.par c.slot)) ::
        factsFrom ((ixLive 2481).erase 30) (ixVal P L g c)) := by
  obtain ⟨l0, l1, cnt, neg, slot, par, xb, xn, wpos, aptr, xa, m0, m1, n0, n1, e0, e1, f0,
    f1⟩ := c
  fin_cases slot <;> cases par <;> ix_seg

private theorem ringA2_false (c : IxCtl) (hy : ixParNext c.par c.slot = false) :
    SegU kernel Assumptions.all L g 2481
      ((Regs.ixMainPhaseFlip, .pred (ixParNext c.par c.slot)) :: factsFrom ((ixLive 2481).erase 30)
          (ixVal P L g c))
      2488 (factsFrom (ixLive 2488) (ixVal P L g (ring c))) := by
  obtain ⟨l0, l1, cnt, neg, slot, par, xb, xn, wpos, aptr, xa, m0, m1, n0, n1, e0, e1, f0,
    f1⟩ := c
  dsimp only [ring]
  rw [hy]
  fin_cases slot <;> ix_seg

private theorem ringA2_true (c : IxCtl) (hy : ixParNext c.par c.slot = true) :
    SegU kernel Assumptions.all L g 2481
      ((Regs.ixMainPhaseFlip, .pred (ixParNext c.par c.slot)) :: factsFrom ((ixLive 2481).erase 30)
          (ixVal P L g c))
      2488 (factsFrom (ixLive 2488) (ixVal P L g (ring c))) := by
  obtain ⟨l0, l1, cnt, neg, slot, par, xb, xn, wpos, aptr, xa, m0, m1, n0, n1, e0, e1, f0,
    f1⟩ := c
  dsimp only [ring]
  rw [hy]
  fin_cases slot <;> ix_seg

/-- The parity's `selp` on its test and the slot's advance (pcs 2481–2487). -/
theorem ringA2 (c : IxCtl) :
    SegU kernel Assumptions.all L g 2481
      ((Regs.ixMainPhaseFlip, .pred (ixParNext c.par c.slot)) :: factsFrom ((ixLive 2481).erase 30)
          (ixVal P L g c))
      2488 (factsFrom (ixLive 2488) (ixVal P L g (ring c))) := by
  by_cases hy : ixParNext c.par c.slot = true
  · exact ringA2_true c hy
  · exact ringA2_false c (Bool.eq_false_iff.mpr hy)

/-- The extra loop's ring update up to the parity's `selp` (pcs 2566–2569). -/
theorem ringB (c : IxCtl) :
    SegU kernel Assumptions.all L g 2566 (ixFacts P L g c .arrB) 2570
      ((Regs.ixExtraPhaseFlip, .pred (ixParNext c.par c.slot)) ::
        factsFrom ((ixLive 2570).erase 45) (ixVal P L g c)) := by
  obtain ⟨l0, l1, cnt, neg, slot, par, xb, xn, wpos, aptr, xa, m0, m1, n0, n1, e0, e1, f0,
    f1⟩ := c
  fin_cases slot <;> cases par <;> ix_seg

/-- The extra loop's parity `selp` and slot advance (pcs 2570–2576). -/
theorem ringB2 (c : IxCtl) :
    SegU kernel Assumptions.all L g 2570
      ((Regs.ixExtraPhaseFlip, .pred (ixParNext c.par c.slot)) :: factsFrom ((ixLive 2570).erase 45)
          (ixVal P L g c))
      2577 (factsFrom (ixLive 2577) (ixVal P L g (ring c))) := by
  obtain ⟨l0, l1, cnt, neg, slot, par, xb, xn, wpos, aptr, xa, m0, m1, n0, n1, e0, e1, f0,
    f1⟩ := c
  dsimp only [ring]
  generalize ixParNext par slot = y
  fin_cases slot <;> cases y <;> ix_seg

/-- The end of a main block up to its back-edge (pcs 2477–2493). -/
theorem walk_endA0 (c : IxCtl) :
    SegU kernel Assumptions.all L g 2477 (ixFacts P L g c .arrA) 2494
      (factsFrom (ixLive 2494) (ixVal P L g (endA c))) := by
  refine SegU.comp (b := 2488) (G := factsFrom (ixLive 2488) (ixVal P L g (ring c)))
    (SegU.comp (ringA c) (ringA2 c)) (by ix_seg)

/-- **The end of a main block**: the next block's head, or past the main loop. -/
theorem walk_endA (c : IxCtl) :
    SegU kernel Assumptions.all L g 2477 (ixFacts P L g c .arrA)
      (mainEnd c).1.pc (ixFacts P L g (mainEnd c).2 (mainEnd c).1) := by
  refine SegU.comp (walk_endA0 c) ?_
  refine segmentPick (r := 31) (x := .pred (scmpi .ne .b (addi c.neg 1) 0))
    (mem_factsFrom_eq (show 31 ∈ ixLive 2494 by decide +kernel) rfl) ?_
  refine SegU.comp (branchLocal _ (mla_code% 2494) bra_rule noSegments.segFreePc) ?_
  cases h : scmpi .ne .b (addi c.neg 1) 0
  · rw [show mainEnd c = ixMainDone (endA c) by
      unfold mainEnd; dsimp only; rw [h]; rfl]
    exact SegU.comp (b := 2495) (G := factsFrom (ixLive 2495) (ixVal P L g (endA c)))
      (by ix_seg) (ixw_done _)
  · rw [show mainEnd c = mainTop (endA c) by
      unfold mainEnd; dsimp only; rw [h]; rfl]
    exact SegU.comp (b := 2426) (G := factsFrom (ixLive 2426) (ixVal P L g (endA c)))
      (by ix_seg) (walk_top _)

/-- The main loop's entry words. -/
abbrev entryA (P : Params) (L : Launch) (g : Nat) (c : IxCtl) : IxCtl :=
  { c with
    neg := neg32 (ixNmin c.l0 c.l1), par := false, cnt := i32 0, slot := 0, wpos := ixPos0 L g,
    aptr := ixAp0 P L g, n0 := c.m0, n1 := c.m1 }

/-- After the first pair, into the main loop (pcs 2404–2425). -/
theorem walk_entryM (c : IxCtl) (y0 y1 : BitVec 64)
    (h : scmpi .lt .s (ixNmin c.l0 c.l1) 1 = false) :
    SegU kernel Assumptions.all L g 2404
      ((2974, w32 y0) :: (2973, w32 y1) :: ixFacts P L g c .pre) 2426
      (factsFrom (ixLive 2426) (ixVal P L g (entryA P L g { c with m0 := y0, m1 := y1 }))) := by
  ix_br 2409 18 (scmpi .lt .s (ixNmin c.l0 c.l1) 1)
    { c with m0 := y0, m1 := y1, slot := 0, par := false } (mla_code% 2409)
  rw [h]; ix_seg

/-- After the first pair, past the main loop (pcs 2404–2409). -/
theorem walk_entryD (c : IxCtl) (y0 y1 : BitVec 64)
    (h : scmpi .lt .s (ixNmin c.l0 c.l1) 1 = true) :
    SegU kernel Assumptions.all L g 2404
      ((2974, w32 y0) :: (2973, w32 y1) :: ixFacts P L g c .pre) 2495
      (factsFrom (ixLive 2495)
        (ixVal P L g { c with m0 := y0, m1 := y1, slot := 0, par := false })) := by
  ix_br 2409 18 (scmpi .lt .s (ixNmin c.l0 c.l1) 1)
    { c with m0 := y0, m1 := y1, slot := 0, par := false } (mla_code% 2409)
  rw [h]; ix_seg

/-- **After the first pair.** -/
theorem walk_entry (c : IxCtl) (y0 y1 : BitVec 64) :
    SegU kernel Assumptions.all L g 2404
      ((2974, w32 y0) :: (2973, w32 y1) :: ixFacts P L g c .pre)
      (afterPre P L g { c with m0 := y0, m1 := y1 }).1.pc
      (ixFacts P L g (afterPre P L g { c with m0 := y0, m1 := y1 }).2
        (afterPre P L g { c with m0 := y0, m1 := y1 }).1) := by
  cases h : scmpi .lt .s (ixNmin c.l0 c.l1) 1
  · rw [show afterPre P L g { c with m0 := y0, m1 := y1 } =
      mainTop (entryA P L g { c with m0 := y0, m1 := y1 }) by
      unfold afterPre mainEntry; rw [h]; rfl]
    exact SegU.comp (walk_entryM c y0 y1 h) (walk_top _)
  · rw [show afterPre P L g { c with m0 := y0, m1 := y1 } =
      ixMainDone { c with m0 := y0, m1 := y1, slot := 0, par := false } by
      unfold afterPre ixNoMain; rw [h]; rfl]
    exact SegU.comp (walk_entryD c y0 y1 h) (ixw_done _)

/-! ### The extra loop -/

theorem walk_xtopW (c : IxCtl) (h : scmp .ge .s (addi c.xb 1) (ixNblk c.l0 c.l1) = true) :
    SegU kernel Assumptions.all L g 2512 (factsFrom (ixLive 2512) (ixVal P L g c)) 2534
      (ixFacts P L g { c with xb := addi c.xb 1 } .wB) := by
  ix_br 2514 34 (scmp .ge .s (addi c.xb 1) (ixNblk c.l0 c.l1)) { c with xb := addi c.xb 1 }
    (mla_code% 2514)
  rw [h]
  exact SegU.comp (b := 2520) (G := factsFrom (ixLive 2520) (ixVal P L g
    { c with xb := addi c.xb 1 })) (by ix_seg) (ixu_xhead _)

theorem walk_xtopP (c : IxCtl) (h : scmp .ge .s (addi c.xb 1) (ixNblk c.l0 c.l1) = false) :
    SegU kernel Assumptions.all L g 2512 (factsFrom (ixLive 2512) (ixVal P L g c)) 2517
      (ixFacts P L g { c with xb := addi c.xb 1 } .xpf) := by
  ix_br 2514 34 (scmp .ge .s (addi c.xb 1) (ixNblk c.l0 c.l1)) { c with xb := addi c.xb 1 }
    (mla_code% 2514)
  rw [h]; ix_seg

/-- **The extra loop's head.** -/
theorem walk_xtop (c : IxCtl) :
    SegU kernel Assumptions.all L g 2512 (factsFrom (ixLive 2512) (ixVal P L g c))
      (xTop c).1.pc (ixFacts P L g (xTop c).2 (xTop c).1) := by
  cases h : scmp .ge .s (addi c.xb 1) (ixNblk c.l0 c.l1)
  · rw [show xTop c = (.xpf, { c with xb := addi c.xb 1 }) by
      unfold xTop; dsimp only; rw [h]; rfl]
    exact walk_xtopP c h
  · rw [show xTop c = (.wB, { c with xb := addi c.xb 1 }) by
      unfold xTop; dsimp only; rw [h]; rfl]
    exact walk_xtopW c h

/-- The control words after an extra block. -/
abbrev endB (c : IxCtl) : IxCtl :=
  { c with
    par := ixParNext c.par c.slot, slot := c.slot + 1, xn := addi c.xn 1, xa := addi c.xa 64,
    e0 := c.f0, e1 := c.f1 }

/-- The end of an extra block up to its back-edge (pcs 2566–2581). -/
theorem walk_endB0 (c : IxCtl) :
    SegU kernel Assumptions.all L g 2566 (ixFacts P L g c .arrB) 2582
      (factsFrom (ixLive 2582) (ixVal P L g (endB c))) := by
  refine SegU.comp (b := 2577) (G := factsFrom (ixLive 2577) (ixVal P L g (ring c)))
    (SegU.comp (ringB c) (ringB2 c)) (by ix_seg)

/-- **The end of an extra block**: the next block's head, or named barrier 12. -/
theorem walk_endB (c : IxCtl) :
    SegU kernel Assumptions.all L g 2566 (ixFacts P L g c .arrB)
      (xEnd c).1.pc (ixFacts P L g (xEnd c).2 (xEnd c).1) := by
  refine SegU.comp (walk_endB0 c) ?_
  refine segmentPick (r := 46) (x := .pred (scmpi .ne .b (addi c.xn 1) 0))
    (mem_factsFrom_eq (show 46 ∈ ixLive 2582 by decide +kernel) rfl) ?_
  refine SegU.comp (branchLocal _ extraLoopBackCode bra_rule noSegments.segFreePc) ?_
  cases h : scmpi .ne .b (addi c.xn 1) 0
  · rw [show xEnd c = (.bar, endB c) by
      unfold xEnd; dsimp only; rw [h]; rfl]
    ix_seg
  · rw [show xEnd c = xTop (endB c) by
      unfold xEnd; dsimp only; rw [h]; rfl]
    exact SegU.comp (b := 2512) (G := factsFrom (ixLive 2512) (ixVal P L g (endB c)))
      (by ix_seg) (walk_xtop _)

/-- The extra loop's entry words. -/
abbrev entryB (L : Launch) (g : Nat) (c : IxCtl) : IxCtl :=
  { c with
    xn := sub32 c.xb (ixNblk c.l0 c.l1), xa := ixXa0 L g, f0 := c.e0, f1 := c.e1 }

theorem walk_xentryL (c : IxCtl) (y0 y1 : BitVec 64)
    (h : scmp .ge .s c.xb (ixNblk c.l0 c.l1) = false) :
    SegU kernel Assumptions.all L g 2502
      ((2982, w32 y0) :: (2981, w32 y1) :: ixFacts P L g c .xpre) 2512
      (factsFrom (ixLive 2512) (ixVal P L g (entryB L g { c with e0 := y0, e1 := y1 }))) := by
  ix_br 2503 33 (scmp .ge .s c.xb (ixNblk c.l0 c.l1)) { c with e0 := y0, e1 := y1 }
    (mla_code% 2503)
  rw [h]; ix_seg

theorem walk_xentryB (c : IxCtl) (y0 y1 : BitVec 64)
    (h : scmp .ge .s c.xb (ixNblk c.l0 c.l1) = true) :
    SegU kernel Assumptions.all L g 2502
      ((2982, w32 y0) :: (2981, w32 y1) :: ixFacts P L g c .xpre) 2585
      (ixFacts P L g { c with e0 := y0, e1 := y1 } .bar) := by
  ix_br 2503 33 (scmp .ge .s c.xb (ixNblk c.l0 c.l1)) { c with e0 := y0, e1 := y1 }
    (mla_code% 2503)
  rw [h]; ix_seg

/-- **After the extra cache's first pair.** -/
theorem walk_xentry (c : IxCtl) (y0 y1 : BitVec 64) :
    SegU kernel Assumptions.all L g 2502
      ((2982, w32 y0) :: (2981, w32 y1) :: ixFacts P L g c .xpre)
      (afterXpre L g { c with e0 := y0, e1 := y1 }).1.pc
      (ixFacts P L g (afterXpre L g { c with e0 := y0, e1 := y1 }).2
        (afterXpre L g { c with e0 := y0, e1 := y1 }).1) := by
  cases h : scmp .ge .s c.xb (ixNblk c.l0 c.l1)
  · rw [show afterXpre L g { c with e0 := y0, e1 := y1 } =
      xTop (entryB L g { c with e0 := y0, e1 := y1 }) by
      unfold afterXpre; rw [h]; rfl]
    exact SegU.comp (walk_xentryL c y0 y1 h) (walk_xtop _)
  · rw [show afterXpre L g { c with e0 := y0, e1 := y1 } =
      (.bar, { c with e0 := y0, e1 := y1 }) by
      unfold afterXpre; rw [h]; rfl]
    exact walk_xentryB c y0 y1 h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # Helpers for the index warp's step obligations

* `one_el`: a site of one element is stepped at element 0 (at any other element the invariant
  is false and the obligation is void); `ix_site` opens such a site's state.
* `pollAt`: a poll (the wait, the branch on its predicate, the jump back) going on to a site by a
  segment.
* `pairAt`: an element of an index pair's `.nc` load (any payload), going on by a segment after
  the second.
* `stAt`: an element of a coordinate pair's store, then the validity byte or the arrival by the
  lane's test. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

/-- A site of one element: the obligation at element 0 is the obligation. -/
theorem one_el {d : D} (h1 : d.site.elems = 1)
    (h : (sites P L g).StepAt { d with el := 0 }) : (sites P L g).StepAt d := by
  have key : (sites P L g).inv d → d = { d with el := 0 } := by
    intro hi
    change d.el < d.site.elems at hi
    cases d; simp only [D.mk.injEq]; simp_all
  exact ⟨fun hi => key hi ▸ h.site (by rw [← key hi]; exact hi),
    fun ins ht hi => key hi ▸ h.step ins (key hi ▸ ht) (key hi ▸ hi)⟩

/-- A state at a site's first element satisfies the invariant. -/
theorem inv_ofC (p : IxSite × IxCtl) : (sites P L g).inv (ofC p) :=
  show 0 < p.1.elems from IxSite.elems_pos _

set_option hygiene false in
/-- Open a one-element site's state `d` (hypothesis `hs` names its site) at element 0. -/
macro "ix_site" : tactic => `(tactic| (
  obtain ⟨s, el, ac, c⟩ := d
  dsimp only at hs; subst hs
  refine one_el rfl ?_))

/-- **A poll** at `pc` (the branch on its predicate at `pc + 1` to `tgt`, the jump back at
`pc + 2`) at a state of element 0: on success the site `s` by the segment `seg`. -/
theorem pollAt {d : D} {s : IxSite} {pc r base tgt : Nat} {off : Int} {par : Opnd}
    {acq : Bool} {sc : MbarScope} (hp : d.site.pc = pc)
    (hc : kernel.code[pc]? = some ⟨none, .mbarWait r base off par acq sc⟩)
    (hb : kernel.code[pc + 1]? = some ⟨some (r, false), .bra tgt false⟩)
    (hj : kernel.code[pc + 2]? = some ⟨none, .bra pc false⟩)
    (hoff : r ∉ ixLive pc) (he : d.el = 0)
    (hn : ∀ m q ok sc', succ P L g d ⟨d.site.pc, .wait m q ok acq sc'⟩ =
      some (some (if ok then { d with site := s } else d)))
    (seg : SegU kernel Assumptions.all L g tgt (ixFacts P L g d.c d.site) s.pc
      (ixFacts P L g d.c s)) : (sites P L g).StepAt d := by
  have ha : ∀ x : D, x.el = 0 → D.acc x = [] := fun x hx => by
    simp only [D.acc, hx]
  have hi : ∀ x : D, x.el = 0 → (sites P L g).inv x := fun x hx => by
    change x.el < x.site.elems; rw [hx]; exact IxSite.elems_pos _
  refine waitSite (C := sites P L g) (dst := fun ok => if ok then { d with site := s } else d)
    (facts := fun d => ixFacts P L g d.c d.site)
    (by show kernel.code[d.site.pc]? = _; rw [hp]; exact hc) trivial
    (by change _ ∉ (factsFrom _ _).map Prod.fst; rw [factsFrom_keys, hp]; exact hoff) hn ?_ ?_ ?_ ?_
  · intro t ht
    exact ⟨ht.1, ht.2.1.trans he, ht.2.2.1.trans (ha d he), ht.2.2.2⟩
  · intro ok t ht
    cases ok
    · exact ⟨ht.1, ht.2.1.trans he.symm, ht.2.2.1.trans (ha d he).symm, ht.2.2.2⟩
    · exact ⟨ht.1, ht.2.1.trans he.symm, ht.2.2.1.trans (ha { d with site := s } he).symm,
        ht.2.2.2⟩
  · intro ok
    cases ok
    · exact hi d he
    · exact hi { d with site := s } he
  · intro ok
    cases ok
    · change SegU _ _ _ _ (d.site.pc + 1) _ d.site.pc _; rw [hp]
      exact SegU.comp (branchLocal false hb bra_rule noSegments.segFreePc)
        (branchU hj)
    · change SegU _ _ _ _ (d.site.pc + 1) _ s.pc _; rw [hp]
      exact SegU.comp (branchLocal true hb bra_rule noSegments.segFreePc) seg

/-- A non-last element of an index pair keeps the first word. -/
theorem ld_more {d : D} {nf : BitVec 64 → BitVec 64 → D} {y : BitVec 64}
    (hld : isLd d.site = true) (h2 : d.site.elems = 2) (hm : d.el + 1 < 2) :
    ldNext d y nf = { d with el := d.el + 1, ac := [.bits 32 y] } ∧
      D.acc { d with el := d.el + 1, ac := [.bits 32 y] } = d.acc ++ [.bits 32 y] ∧
      d.el + 1 < d.site.elems := by
  have h0 : d.el = 0 := by omega
  refine ⟨ite_eq_left hm, ?_, by rw [h2]; exact hm⟩
  simp only [D.acc, D.w0, h0, hld, Bool.cond_true, List.nil_append]

/-- The last element of an index pair ends in the state of its two words. -/
theorem ld_last {d : D} {nf : BitVec 64 → BitVec 64 → D} {y : BitVec 64} (hm : ¬ d.el + 1 < 2) :
    ldNext d y nf = nf d.w0 y := ite_eq_right hm

section

local notation "S" => sites P L g

/-- An element of a vector `.nc` load into registers the facts do not name before it. -/
private theorem pairLoad {d : D} {dok : BitVec 64 → D} {a : MemAccess} {live : List Nat}
    {val : Nat → Value} {base w : Nat} {sp : Space}
    (hc0 : kernel.code[(S).pc d]? = some ⟨none, .mem a⟩) (hl : (Op.mem a).isLocal = false)
    (hru : a.rule = some .threadAccess) (hloc : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = true) (hregs : a.regs = [r0, r1]) (hr01 : r0 ≠ r1)
    (hlast : ¬ (S).sub d + 1 < 2 → (S).acc d = [.bits 32 y0])
    (hok : ∀ x bs y, rebuild 3 bs = .ok (.bits 32 y) →
      (S).next d ⟨(S).pc d, .nc x bs⟩ = some (some (dok y)))
    (hoth : ∀ x bs v, rebuild 3 bs = .ok v → (∀ y, v ≠ .bits 32 y) →
      (S).next d ⟨(S).pc d, .nc x bs⟩ = some none)
    (herr : ∀ x bs f, rebuild 3 bs = .error f → (S).next d ⟨(S).pc d, .nc x bs⟩ = none)
    (mid : (S).sub d + 1 < 2 → ∀ y, (S).pc (dok y) = (S).pc d ∧
      (S).sub (dok y) = (S).sub d + 1 ∧ (S).acc (dok y) = (S).acc d ++ [.bits 32 y] ∧
      ixFacts P L g (dok y).c (dok y).site = ixFacts P L g d.c d.site ∧ (S).inv (dok y))
    (hF : ixFacts P L g d.c d.site = factsFrom live val) (hoff : ∀ r ∈ live, r ∉ a.regs)
    (last : ¬ (S).sub d + 1 < 2 → ∀ y, (S).sub (dok y) = 0 ∧ (S).acc (dok y) = [] ∧
      (S).inv (dok y) ∧ SegU kernel Assumptions.all L g ((S).pc d + 1)
        ((r0, .bits 32 y0) :: (r1, .bits 32 y) :: ixFacts P L g d.c d.site)
        ((S).pc (dok y)) (ixFacts P L g (dok y).c (dok y).site)) :
    (sites P L g).StepAt d where
  site := fun _ => ⟨_, hc0, hl, trivial⟩
  step := by
    intro t e u ins h hi hc hf
    obtain rfl := Option.some.inj (hc.symm.trans hc0)
    obtain ⟨x, bs, rfl, rfl⟩ := ncFiring hru hloc hb hk hsem hnc hf
    obtain ⟨hP, hS0, hA, hFl, hR⟩ := h
    cases hv : rebuild 3 bs with
    | error f =>
      exact .inr ⟨herr x bs f hv,
        V5.Core.Machine.dead_of_fault (K := kernel) (A := Assumptions.all) (L := L) (g := g)
          (f := f) (u := afterLoad t a.regs bs) (by simp [afterLoad, hv])⟩
    | ok v =>
      by_cases hb32 : ∃ y, v = .bits 32 y
      · obtain ⟨y, rfl⟩ := hb32
        have hlen : a.regs.length = 2 := by rw [hregs]; rfl
        by_cases hm : (S).sub d + 1 < 2
        · obtain ⟨hpc, hs, ha, hF', hinv⟩ := mid hm y
          have hm' : t.sub + 1 < a.regs.length := by rw [hS0, hlen]; exact hm
          have hu : afterLoad t a.regs bs =
              { t with sub := t.sub + 1, acc := t.acc ++ [.bits 32 y] } := by
            simp [afterLoad, hv, hm']
          rw [hu]
          refine .inl (.inr ⟨dok y, _, hok x bs y hv, .refl,
            .inl ⟨⟨?_, ?_, ?_, hFl, ?_⟩, hinv⟩⟩)
          · exact hP.trans hpc.symm
          · show t.sub + 1 = (S).sub (dok y)
            rw [hS0, hs]
          · show t.acc ++ [.bits 32 y] = (S).acc (dok y)
            rw [hA, ha]
          · rw [hF']; exact hR
        · obtain ⟨hs0, ha0, hinv, seg⟩ := last hm y
          have h0 := hlast hm
          have hm' : ¬ t.sub + 1 < a.regs.length := by rw [hS0, hlen]; exact hm
          have hacc : t.acc = [.bits 32 y0] := hA.trans h0
          have hm2 : ¬ t.sub = 0 := by omega
          have hu : afterLoad t a.regs bs =
              { setRegs t [r0, r1] [.bits 32 y0, .bits 32 y] with
                pc := t.pc + 1, sub := 0, acc := [] } := by
            simp [afterLoad, hv, hm2, hacc, hregs]
          rw [hu]
          obtain ⟨-, -, -, hskF⟩ := setRegsPreservesControl t [r0, r1] [.bits 32 y0, .bits 32 y]
          have hreg := hR
          rw [hF] at hreg
          have hoff' : ∀ r ∈ live, r ∉ [r0, r1] := by rw [← hregs]; exact hoff
          have hAt : At
              { setRegs t [r0, r1] [.bits 32 y0, .bits 32 y] with
                pc := t.pc + 1, sub := 0, acc := [] }
              ((S).pc d + 1) ((r0, .bits 32 y0) :: (r1, .bits 32 y) :: ixFacts P L g d.c d.site) :=
            ⟨by show t.pc + 1 = _; rw [hP], rfl, rfl,
              by show (setRegs t [r0, r1] [.bits 32 y0, .bits 32 y]).fault = none
                 rw [hskF]; exact hFl,
              by
                refine ⟨?_, ?_, ?_⟩
                · show (setRegs t [r0, r1] [.bits 32 y0, .bits 32 y]).regs r0 = _
                  simp [setRegs, setReg, Function.update_of_ne hr01]
                · show (setRegs t [r0, r1] [.bits 32 y0, .bits 32 y]).regs r1 = _
                  simp [setRegs, setReg]
                · rw [hF]
                  exact holds_setRegs_frame hreg (fun r hr => ⟨hoff' r hr, hr, rfl⟩)⟩
          rcases seg _ hAt with ⟨v, hr, hpc, hsub, hacc, hf, hF⟩ | ⟨v, f, hr, hf⟩
          · exact .inl (.inr ⟨dok y, v, hok x bs y hv, hr,
              .inl ⟨⟨hpc, hsub.trans hs0.symm, hacc.trans ha0.symm, hf, hF⟩, hinv⟩⟩)
          · exact .inl (.inr ⟨dok y, v, hok x bs y hv, hr, .inr ⟨f, hf⟩⟩)
      · exact .inl (.inl (hoth x bs v hv fun y hy => hb32 ⟨y, hy⟩))

end

/-- **An element of an index pair** at site `s` (pc `pc`): a 32-bit word continues; after the
second element the state `nf` of the pair's two words by the segment `seg`, from the facts with
the two words' registers `r0 r1` (the first word is the state's `w0`). -/
theorem pairAt {d : D} {nf : BitVec 64 → BitVec 64 → D} {a : MemAccess}
    {pc base w r0 r1 : Nat} {sp : Space}
    (hp : d.site.pc = pc) (hld : isLd d.site = true) (h2 : d.site.elems = 2)
    (hc : kernel.code[pc]? = some ⟨none, .mem a⟩) (hl : (Op.mem a).isLocal = false)
    (hru : a.rule = some .threadAccess) (hloc : a.locSpace? = some sp)
    (hb : a.addr.base = .reg base w) (hk : a.kind = .load) (hsem : a.sem = .weak)
    (hnc : a.nc = true) (hregs : a.regs = [r0, r1]) (hr01 : r0 ≠ r1)
    (hoff : ∀ x ∈ ixLive pc, x ∉ a.regs)
    (hn : ∀ x bs, succ P L g d ⟨d.site.pc, .nc x bs⟩ = ncPair ⟨d.site.pc, .nc x bs⟩ d nf)
    (hn0 : ∀ y0 y1, (nf y0 y1).el = 0)
    (seg : ∀ y, SegU kernel Assumptions.all L g (pc + 1)
      ((r0, .bits 32 d.w0) :: (r1, .bits 32 y) :: ixFacts P L g d.c d.site)
      (nf d.w0 y).site.pc (ixFacts P L g (nf d.w0 y).c (nf d.w0 y).site)) :
    (sites P L g).StepAt d := by
  have hi0 : ∀ y0 y1, (sites P L g).inv (nf y0 y1) := fun y0 y1 => by
    change (nf y0 y1).el < (nf y0 y1).site.elems
    rw [hn0]; exact IxSite.elems_pos _
  refine pairLoad (dok := fun y => ldNext d y nf) (y0 := d.w0)
    (by show kernel.code[d.site.pc]? = _; rw [hp]; exact hc)
    hl hru hloc hb hk hsem hnc hregs hr01 (fun hm => ?_) (fun x bs y hy => ?_)
    (fun x bs v hv hn32 => ?_) (fun x bs f hf => ?_) (fun hm y => ?_) rfl
    (by rw [hp]; exact hoff) (fun hm y => ?_)
  · have h : ¬ d.el + 1 < 2 := hm
    obtain ⟨k, hk⟩ : ∃ k, d.el = k + 1 := ⟨d.el - 1, by omega⟩
    simp only [D.acc, hk, hld, Bool.cond_true]
  · refine (hn x bs).trans ?_
    simp only [ncPair, hy]
  · refine (hn x bs).trans ?_
    cases v with
    | bits n y =>
      by_cases h32 : n = 32
      · subst h32; exact absurd rfl (hn32 y)
      · simp [ncPair, hv]
    | _ => simp [ncPair, hv]
  · refine (hn x bs).trans ?_
    simp only [ncPair, hf]
  · obtain ⟨he, hacc, hel⟩ := ld_more (y := y) (nf := nf) hld h2 hm
    rw [he]
    exact ⟨rfl, rfl, hacc, rfl, hel⟩
  · rw [ld_last (y := y) (nf := nf) hm]
    refine ⟨hn0 _ _, ?_, hi0 _ _, ?_⟩
    · simp only [D.acc, hn0]
    · change SegU _ _ _ _ (d.site.pc + 1) _ _ _; rw [hp]; exact seg y

/-- **An element of a coordinate pair's store** at site `s` (pc `pc`): after the second, the
state `n` by the segment `seg`. -/
theorem stAt {d n : D} {a : MemAccess} {pc : Nat} (hp : d.site.pc = pc)
    (hld : isLd d.site = false) (h2 : d.site.elems = 2)
    (hc : kernel.code[pc]? = some ⟨none, .mem a⟩) (hl : (Op.mem a).isLocal = false)
    (hst : a.kind = .store) (hlen : a.srcs.length = 2)
    (hn : ∀ e, succ P L g d e = some (some (stNext d n))) (hn0 : n.el = 0)
    (hna : isLd n.site = false)
    (seg : SegU kernel Assumptions.all L g (pc + 1) (ixFacts P L g d.c d.site) n.site.pc
      (ixFacts P L g n.c n.site)) : (sites P L g).StepAt d := by
  have hacc : ∀ x : D, isLd x.site = false → D.acc x = [] := fun x hx => by
    unfold D.acc; split <;> simp only [hx, Bool.cond_false]
  refine vectorStoreSite (C := sites P L g) (facts := fun d => ixFacts P L g d.c d.site)
    (dn := stNext d n) (fun _ _ => Iff.rfl) trivial
    (by show kernel.code[d.site.pc]? = _; rw [hp]; exact hc) hl hst hn (hacc d hld)
    (fun hm => ?_) (fun hm => ?_)
  · have h : d.el + 1 < 2 := by rw [hlen] at hm; exact hm
    have he : stNext d n = { d with el := d.el + 1, ac := [] } := ite_eq_left h
    rw [he]
    exact ⟨rfl, rfl, hacc { d with el := d.el + 1, ac := [] } hld, rfl,
      by show d.el + 1 < d.site.elems; rw [h2]; exact h⟩
  · have h : ¬ d.el + 1 < 2 := by rw [hlen] at hm; exact hm
    have he : stNext d n = n := ite_eq_right h
    rw [he]
    refine ⟨hn0, hacc n hna, ?_, ?_⟩
    · change n.el < n.site.elems; rw [hn0]; exact IxSite.elems_pos _
    · change SegU _ _ _ _ (d.site.pc + 1) _ _ _; rw [hp]; exact seg

set_option hygiene false in
/-- A scalar event that continues at the next instruction, at code lemma `c` (`ev` proves the
continuation from `hf`), to the state `dn`; the segment after it is left. -/
macro "ix_adv " c:term:max " to " dn:term:max " by " ev:tacticSeq : tactic => `(tactic| (
  refine advanceAtZeroSite (C := sites P L g) (dn := $dn)
    (facts := fun d => ixFacts P L g d.c d.site) (fun _ _ => Iff.rfl) trivial
    $c rfl (fun hf => by $ev) (fun _ => rfl) rfl rfl rfl rfl (IxSite.elems_pos _) ?_))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's obligations at its length loads and first index pairs

The length loads (`lenA`, `lenB`) continue with the recorded word: the second length's load when
its pointer is set, else the block counts' tests (`ixw_lens`). The first pairs of the two caches
(`pre`, `xpre`) continue on any payload into the loops' entries (`walk_entry`, `walk_xentry`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

/-- After the first length `x` (pcs 2361–2365). -/
theorem lenA_seg (c : IxCtl) (x : BitVec 64) :
    SegU kernel Assumptions.all L g 2361 ((2968, .bits 32 x) :: ixFacts P L g c .lenA)
      (ixAfterA P { c with l0 := x }).1.pc
      (ixFacts P L g (ixAfterA P { c with l0 := x }).2 (ixAfterA P { c with l0 := x }).1) := by
  cases hz : eqz64 (pw8 (P.extraTopkLenBase.getD 0))
  · rw [show ixAfterA P { c with l0 := x } = (.lenB, { c with l0 := x }) by
      unfold ixAfterA; rw [hz]; rfl]
    ix_br 2362 16 (eqz64 (pw8 (P.extraTopkLenBase.getD 0))) { c with l0 := x } (mla_code% 2362)
    rw [hz]; ix_seg
  · rw [show ixAfterA P { c with l0 := x } = ixLens { c with l0 := x } by
      unfold ixAfterA; rw [hz]; rfl]
    ix_br 2362 16 (eqz64 (pw8 (P.extraTopkLenBase.getD 0))) { c with l0 := x } (mla_code% 2362)
    rw [hz]
    exact SegU.comp (b := 2366) (G := factsFrom (ixLive 2366) (ixVal P L g { c with l0 := x }))
      (by ix_seg) (ixw_lens _)

/-- A register the second length does not change. -/
theorem val_l1 (c : IxCtl) (x : BitVec 64) {r : Nat} (hr : r ∈
    [460, 466, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 2968, 3011,
      3012]) :
    ixVal P L g c r = ixVal P L g { c with l1 := x } r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [ixVal, ixVals, ixLoop, ixSetup, List.lookup, List.cons_append, List.nil_append]
     try rfl)

/-- The facts after the second length are the table's with the loaded word (stated per register:
the unifier would evaluate the two tables). -/
theorem lenB_facts (c : IxCtl) (x : BitVec 64) (R : Nat → Option Value)
    (hR : Holds R ((2969, .bits 32 x) :: ixFacts P L g c .lenB)) :
    Holds R (factsFrom (ixLive 2366) (ixVal P L g { c with l1 := x })) := by
  refine holds_of_pointwise fun r hr => ?_
  rw [show ixLive 2366 =
    [460, 466, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 2968, 2969,
      3011, 3012] by decide +kernel] at hr
  by_cases h69 : r = 2969
  · subst h69; exact holds_mem hR List.mem_cons_self
  · have hm : r ∈
        [460, 466, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 2968,
          3011, 3012] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; omega
    rw [← val_l1 c x hm]
    refine holds_mem hR (List.mem_cons_of_mem _ (mem_factsFrom ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide +kernel

/-- After the second length `x` (pcs 2366 on). -/
theorem lenB_seg (c : IxCtl) (x : BitVec 64) :
    SegU kernel Assumptions.all L g 2366 ((2969, .bits 32 x) :: ixFacts P L g c .lenB)
      (ixLens { c with l1 := x }).1.pc
      (ixFacts P L g (ixLens { c with l1 := x }).2 (ixLens { c with l1 := x }).1) :=
  SegU.comp (SegU.of_seg (Seg.weaken_end (Seg.refl 2366 _) (lenB_facts c x))) (ixw_lens _)

theorem stepAt_lenA (d : D) (hs : d.site = .lenA) : (sites P L g).StepAt d := by
  ix_site
  refine wordLoadSite (C := sites P L g)
    (facts := fun d => ixFacts P L g d.c d.site) (f := fun x => ofC (ixAfterA P { c with l0 := x }))
    (fun _ _ => Iff.rfl) trivial Shard4.code_load_35
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl)
    (not_mem_factsFrom (live := ixLive 2360) (by decide +kernel))
    (fun _ => rfl) (fun _ => rfl) (fun _ => IxSite.elems_pos _) (fun x => lenA_seg c x)

theorem stepAt_lenB (d : D) (hs : d.site = .lenB) : (sites P L g).StepAt d := by
  ix_site
  exact wordLoadSite (C := sites P L g)
    (facts := fun d => ixFacts P L g d.c d.site) (f := fun x => ofC (ixLens { c with l1 := x }))
    (fun _ _ => Iff.rfl) trivial Shard4.code_load_36
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl)
    (not_mem_factsFrom (live := ixLive 2365) (by decide +kernel))
    (fun _ => rfl) (fun _ => rfl) (fun _ => IxSite.elems_pos _) (fun x => lenB_seg c x)

theorem stepAt_pre (d : D) (hs : d.site = .pre) : (sites P L g).StepAt d := by
  obtain ⟨s, el, ac, c⟩ := d
  dsimp only at hs; subst hs
  exact pairAt (nf := fun y0 y1 => ofC (afterPre P L g { c with m0 := y0, m1 := y1 }))
    (pc := 2403) (r0 := 2974) (r1 := 2973) rfl rfl rfl Shard4.code_load_37 rfl rfl rfl rfl rfl rfl
    rfl rfl (by decide) (by decide +kernel) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun y => walk_entry c (D.w0 ⟨_, el, ac, c⟩) y)

theorem stepAt_xpre (d : D) (hs : d.site = .xpre) : (sites P L g).StepAt d := by
  obtain ⟨s, el, ac, c⟩ := d
  dsimp only at hs; subst hs
  exact pairAt (nf := fun y0 y1 => ofC (afterXpre L g { c with e0 := y0, e1 := y1 }))
    (pc := 2501) (r0 := 2982) (r1 := 2981) rfl rfl rfl Shard4.code_load_39 rfl rfl rfl rfl rfl rfl
    rfl rfl (by decide) (by decide +kernel) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun y => walk_xentry c (D.w0 ⟨_, el, ac, c⟩) y)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's obligations in its main loop

Per block of the main cache: the next pair's load (`pf`, any payload), the wait on the slot's
`valid_coord_free` (`wA`), the two data shuffles (`sA1`, `sA2`), the coordinate pair's store
(`stA`), the validity byte (`bA`) and the arrival on `valid_coord_ready` (`arrA`), then the
block's end (`walk_endA`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

theorem stepAt_pf (d : D) (hs : d.site = .pf) : (sites P L g).StepAt d := by
  obtain ⟨s, el, ac, c⟩ := d
  dsimp only at hs; subst hs
  refine pairAt (nf := fun y0 y1 => ofC (.wA, { c with n0 := y0, n1 := y1 })) (pc := 2429)
    (r0 := 2976) (r1 := 2975) rfl rfl rfl Shard4.code_load_38 rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide) (by decide +kernel) (fun _ _ => rfl) (fun _ _ => rfl) fun y => ?_
  exact SegU.comp (b := 2432)
    (G := factsFrom (ixLive 2432)
      (ixVal P L g { c with n0 := D.w0 ⟨_, el, ac, c⟩, n1 := y })) (by ix_seg)
    (ixu_head _)

theorem stepAt_wA (d : D) (hs : d.site = .wA) : (sites P L g).StepAt d := by
  ix_site
  exact pollAt (s := .sA1) (pc := 2446) rfl (mla_code% 2446) (mla_code% 2447) (mla_code% 2448)
    (by decide +kernel) rfl (fun m q ok sc' => by cases ok <;> rfl)
    (ixu_val c)

/-- A shuffle records the received word and follows the index role's local path. -/
private theorem indexShuffleStep {d : D} {dst : Value → D} {mode : ShflMode}
    {ty : Option DType} {r p : Nat} {a b c mask : Opnd}
    (hc : kernel.code[d.site.pc]? = some ⟨none, .warp
      ⟨.shfl mode, ty, [some r, some p], [a, b, c], some mask⟩⟩)
    (hr : ∀ q ∈ ixFacts P L g d.c d.site, q.1 ≠ r)
    (hp : ∀ q ∈ ixFacts P L g d.c d.site, q.1 ≠ p) (hrp : r ≠ p)
    (hn : ∀ m av bv cv recv ok, succ P L g d ⟨d.site.pc, .shfl m av bv cv recv ok⟩ =
      some (some (dst recv))) (hs : d.el = 0) (ha : d.acc = [])
    (hl : ∀ recv ok, (dst recv).el = 0 ∧ (dst recv).acc = [] ∧
      (sites P L g).inv (dst recv) ∧
      SegU kernel Assumptions.all L g (d.site.pc + 1)
        ((p, .pred ok) :: (r, recv) :: ixFacts P L g d.c d.site) (dst recv).site.pc
        (ixFacts P L g (dst recv).c (dst recv).site)) : (sites P L g).StepAt d := by
  refine ⟨fun _ => ⟨_, hc, rfl, trivial⟩, ?_⟩
  intro t e u ins ht _ hcode hf
  obtain rfl := Option.some.inj (hcode.symm.trans hc)
  obtain ⟨av, bv, cv, recv, ok, rfl, rfl⟩ := shuffleFiring hf
  obtain ⟨hpc, hsub, hacc, hf, hF⟩ := ht
  have h0 : At (setReg t r recv) d.site.pc ((r, recv) :: ixFacts P L g d.c d.site) :=
    ⟨hpc, hsub.trans hs, hacc.trans ha, hf, Function.update_self .., holds_update hF hr⟩
  have hp' (q) (hq : q ∈ (r, recv) :: ixFacts P L g d.c d.site) : q.1 ≠ p := by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hrp
    · exact hp q hq
  obtain ⟨hsub', hacc', hi, hseg⟩ := hl recv ok
  refine .inl (.inr ⟨dst recv, ?_⟩)
  rcases hseg _ (At.set h0 hp') with ⟨s, hrun, hpc', hsb, hac, hfl, hG⟩ | ⟨s, f, hrun, ho⟩
  · exact ⟨s, hn _ _ _ _ _ _, hrun,
      .inl ⟨⟨hpc', hsb.trans hsub'.symm, hac.trans hacc'.symm, hfl, hG⟩, hi⟩⟩
  · exact ⟨s, hn _ _ _ _ _ _, hrun, .inr ⟨f, ho⟩⟩

theorem stepAt_sA1 (d : D) (hs : d.site = .sA1) : (sites P L g).StepAt d := by
  ix_site
  refine indexShuffleStep (P := P) (L := L) (g := g)
    (dst := fun r => ⟨.sA2, 0, ac, { c with rv1 := r }⟩)
    Shard4.code_shfl_3
    (not_mem_factsFrom (live := ixLive 2464) (by decide +kernel))
    (not_mem_factsFrom (live := ixLive 2464) (by decide +kernel)) (by decide)
    (fun _ _ _ _ _ _ => rfl) rfl rfl (fun recv _ => ?_)
  refine ⟨rfl, rfl, IxSite.elems_pos _, ?_⟩
  refine orReceived (pc := 2465) (mla_code% 2465) (va := recv)
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (mem_factsFrom_eq (show 605 ∈ ixLive 2464 by decide +kernel) rfl)))
    (by ix_hd) ix_hL (h := ?_)
  ix_seg

theorem stepAt_sA2 (d : D) (hs : d.site = .sA2) : (sites P L g).StepAt d := by
  ix_site
  refine indexShuffleStep (P := P) (L := L) (g := g)
    (dst := fun r => ⟨.stA, 0, ac, { c with rv2 := r }⟩) Shard4.code_shfl_4
    (not_mem_factsFrom (live := ixLive 2467) (by decide +kernel))
    (not_mem_factsFrom (live := ixLive 2467) (by decide +kernel)) (by decide)
    (fun _ _ _ _ _ _ => rfl) rfl rfl (fun recv _ => ?_)
  refine ⟨rfl, rfl, IxSite.elems_pos _, ?_⟩
  refine orReceived (pc := 2468) (mla_code% 2468) (vr := recv)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (mem_factsFrom_eq (show 608 ∈ ixLive 2467 by decide +kernel) rfl)))
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (by ix_hd) ix_hL (h := ?_)
  ix_seg

/-- After the coordinate pair: the validity byte or the arrival, by the lane's test. -/
theorem stA_seg (c : IxCtl) :
    SegU kernel Assumptions.all L g 2472 (ixFacts P L g c .stA)
      (afterSt L g .bA .arrA).pc (ixFacts P L g c (afterSt L g .bA .arrA)) := by
  cases hk : ixSkipB L g
  · rw [show afterSt L g .bA .arrA = .bA by unfold afterSt; rw [hk]; rfl]
    ix_br 2472 20 (ixSkipB L g) c (mla_code% 2472)
    rw [hk]; ix_seg
  · rw [show afterSt L g .bA .arrA = .arrA by unfold afterSt; rw [hk]; rfl]
    ix_br 2472 20 (ixSkipB L g) c (mla_code% 2472)
    rw [hk]; ix_seg

theorem stepAt_stA (d : D) (hs : d.site = .stA) : (sites P L g).StepAt d := by
  obtain ⟨s, el, ac, c⟩ := d
  dsimp only at hs; subst hs
  exact stAt (n := ofC (afterSt L g .bA .arrA, c)) (pc := 2471) rfl rfl rfl Shard4.code_store_47
    rfl rfl rfl (fun _ => rfl) rfl (by unfold afterSt; split <;> rfl) (stA_seg c)

theorem stepAt_bA (d : D) (hs : d.site = .bA) : (sites P L g).StepAt d := by
  ix_site
  exact scalarStoreSite (C := sites P L g) (facts := fun d => ixFacts P L g d.c d.site)
    (dn := ⟨.arrA, 0, ac, c⟩)
    (fun _ _ => Iff.rfl) trivial (mla_code% 2474) rfl rfl rfl
    (fun _ => rfl) rfl rfl rfl rfl (IxSite.elems_pos _) (by ix_seg)

theorem stepAt_arrA (d : D) (hs : d.site = .arrA) : (sites P L g).StepAt d := by
  ix_site
  ix_adv Shard4.code_mbarArrive_6 to (ofC (mainEnd c)) by exact mbarArriveContinues hf
  exact walk_endA c

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's obligations in its extra loop and at its end

The extra cache's blocks, the same sites as the main loop's (`xpf`, `wB`, `sB1`, `sB2`, `stB`,
`bB`, `arrB`), then named barrier 12 (`bar`) and the return (`exit`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

theorem stepAt_xpf (d : D) (hs : d.site = .xpf) : (sites P L g).StepAt d := by
  obtain ⟨s, el, ac, c⟩ := d
  dsimp only at hs; subst hs
  refine pairAt (nf := fun y0 y1 => ofC (.wB, { c with f0 := y0, f1 := y1 })) (pc := 2517)
    (r0 := 2984) (r1 := 2983) rfl rfl rfl Shard4.code_load_40 rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide) (by decide +kernel) (fun _ _ => rfl) (fun _ _ => rfl) fun y => ?_
  exact SegU.comp (b := 2520)
    (G := factsFrom (ixLive 2520)
      (ixVal P L g { c with f0 := D.w0 ⟨_, el, ac, c⟩, f1 := y })) (by ix_seg)
    (ixu_xhead _)

theorem stepAt_wB (d : D) (hs : d.site = .wB) : (sites P L g).StepAt d := by
  ix_site
  exact pollAt (s := .sB1) (pc := 2534) rfl Shard4.code_mbarWait_12
    (PTX.V5.Cert.codeTable_getElem? Paths4.path_mbarWait_12_branch_ok (List.mem_cons_self ..))
    (PTX.V5.Cert.codeTable_getElem? Paths4.path_entry_295_ok (List.mem_cons_self ..))
    (by decide +kernel) rfl (fun m q ok sc' => by cases ok <;> rfl)
    (ixu_xval c)

theorem stepAt_sB1 (d : D) (hs : d.site = .sB1) : (sites P L g).StepAt d := by
  ix_site
  refine indexShuffleStep (P := P) (L := L) (g := g)
    (dst := fun r => ⟨.sB2, 0, ac, { c with rv1 := r }⟩) Shard4.code_shfl_5
    (not_mem_factsFrom (live := ixLive 2553) (by decide +kernel))
    (not_mem_factsFrom (live := ixLive 2553) (by decide +kernel)) (by decide)
    (fun _ _ _ _ _ _ => rfl) rfl rfl (fun recv _ => ?_)
  refine ⟨rfl, rfl, IxSite.elems_pos _, ?_⟩
  refine orReceived (pc := 2554) (mla_code% 2554) (va := recv)
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (mem_factsFrom_eq (show 644 ∈ ixLive 2553 by decide +kernel) rfl)))
    (by ix_hd) ix_hL (h := ?_)
  ix_seg

theorem stepAt_sB2 (d : D) (hs : d.site = .sB2) : (sites P L g).StepAt d := by
  ix_site
  refine indexShuffleStep (P := P) (L := L) (g := g)
    (dst := fun r => ⟨.stB, 0, ac, { c with rv2 := r }⟩) Shard4.code_shfl_6
    (not_mem_factsFrom (live := ixLive 2556) (by decide +kernel))
    (not_mem_factsFrom (live := ixLive 2556) (by decide +kernel)) (by decide)
    (fun _ _ _ _ _ _ => rfl) rfl rfl (fun recv _ => ?_)
  refine ⟨rfl, rfl, IxSite.elems_pos _, ?_⟩
  refine orReceived (pc := 2557) (mla_code% 2557) (vr := recv)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (mem_factsFrom_eq (show 647 ∈ ixLive 2556 by decide +kernel) rfl)))
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (by ix_hd) ix_hL (h := ?_)
  ix_seg

/-- After the coordinate pair: the validity byte or the arrival, by the lane's test. -/
theorem stB_seg (c : IxCtl) :
    SegU kernel Assumptions.all L g 2561 (ixFacts P L g c .stB)
      (afterSt L g .bB .arrB).pc (ixFacts P L g c (afterSt L g .bB .arrB)) := by
  cases hk : ixSkipB L g
  · rw [show afterSt L g .bB .arrB = .bB by unfold afterSt; rw [hk]; rfl]
    ix_br 2561 35 (ixSkipB L g) c extraStoreBranchCode
    rw [hk]; ix_seg
  · rw [show afterSt L g .bB .arrB = .arrB by unfold afterSt; rw [hk]; rfl]
    ix_br 2561 35 (ixSkipB L g) c extraStoreBranchCode
    rw [hk]; ix_seg

theorem stepAt_stB (d : D) (hs : d.site = .stB) : (sites P L g).StepAt d := by
  obtain ⟨s, el, ac, c⟩ := d
  dsimp only at hs; subst hs
  exact stAt (n := ofC (afterSt L g .bB .arrB, c)) (pc := 2560) rfl rfl rfl Shard5.code_store_49
    rfl rfl rfl (fun _ => rfl) rfl (by unfold afterSt; split <;> rfl) (stB_seg c)

theorem stepAt_bB (d : D) (hs : d.site = .bB) : (sites P L g).StepAt d := by
  ix_site
  exact scalarStoreSite (C := sites P L g) (facts := fun d => ixFacts P L g d.c d.site)
    (dn := ⟨.arrB, 0, ac, c⟩)
    (fun _ _ => Iff.rfl) trivial
    Shard5.code_store_50 rfl rfl rfl
    (fun _ => rfl) rfl rfl rfl rfl (IxSite.elems_pos _) (by ix_seg)

theorem stepAt_arrB (d : D) (hs : d.site = .arrB) : (sites P L g).StepAt d := by
  ix_site
  ix_adv Shard5.code_mbarArrive_7 to (ofC (xEnd c)) by exact mbarArriveContinues hf
  exact walk_endB c

/-- The closing barrier takes the certified branch to the common return. -/
theorem barContinuation {t u : TState} {ins : Instr} {e : Event} {ac : List Value} {c : IxCtl}
    (hat : (sites P L g).AtD ⟨.bar, 0, ac, c⟩ t)
    (hc : kernel.code[2585]? = some ins)
    (hf : Fires 2585 (eventTmpl Assumptions.all L g t ins.op) e (some u)) :
    let v := { PTX.next t with pc := 3611 }
    Relation.ReflTransGen (Tau kernel Assumptions.all L g) u v ∧
      (sites P L g).AtD ⟨.exit, 0, ac, c⟩ v := by
  have hid : t.regs 659 = some (.bits 32 12) :=
    holds_mem hat.2.2.2.2 (mem_factsFrom (show 659 ∈ ixLive 2585 by decide +kernel))
  have hn : t.regs 660 = some (.bits 32 384) :=
    holds_mem hat.2.2.2.2 (mem_factsFrom (show 660 ∈ ixLive 2585 by decide +kernel))
  obtain ⟨_, hu⟩ := ReturnV5.indexBar hc hid hn hf
  cases hu
  have hpc : (PTX.next t).pc = 2586 := congrArg (· + 1) hat.1
  exact ⟨ReturnV5.fromIndexBar hpc hat.2.2.2.1,
    rfl, hat.2.1, hat.2.2.1, hat.2.2.2.1, trivial⟩

theorem stepAt_bar (d : D) (hs : d.site = .bar) : (sites P L g).StepAt d := by
  ix_site
  refine ⟨?_, ?_⟩
  · intro _
    obtain ⟨ins, hc, hl, hg⟩ := ReturnV5.indexBarSite
    exact ⟨ins, hc, hl, hg ▸ trivial⟩
  · intro t e u ins hat _ hc hf
    obtain ⟨hr, hv⟩ := barContinuation hat hc hf
    exact .inl (.inr ⟨⟨.exit, 0, ac, c⟩, _, rfl, hr, .inl ⟨hv, IxSite.elems_pos _⟩⟩)

/-- The return ends the thread: no step reaches a state. -/
theorem stepAt_exit (d : D) (hs : d.site = .exit) : (sites P L g).StepAt d := by
  have hp : (sites P L g).pc d = 3611 := by show d.site.pc = 3611; rw [hs]; rfl
  refine ⟨fun _ => ⟨⟨none, .ret⟩, ReturnV5.code hp, rfl, trivial⟩,
    fun ins _ _ hc hf => ?_⟩
  exact (ReturnV5.noContinuation hp hc hf).elim

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's obligations

Every state of the index warp's control machine obeys its UB-tolerant step obligation
(`Index.stepAt`); one theorem per site, in the three files. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof

variable {P : Params} {L : Launch} {g : Nat}

/-- **Every state of the index warp steps.** -/
theorem stepAt (d : D) : (sites P L g).StepAt d := by
  cases hs : d.site
  · exact stepAt_lenA d hs
  · exact stepAt_lenB d hs
  · exact stepAt_pre d hs
  · exact stepAt_pf d hs
  · exact stepAt_wA d hs
  · exact stepAt_sA1 d hs
  · exact stepAt_sA2 d hs
  · exact stepAt_stA d hs
  · exact stepAt_bA d hs
  · exact stepAt_arrA d hs
  · exact stepAt_xpre d hs
  · exact stepAt_xpf d hs
  · exact stepAt_wB d hs
  · exact stepAt_sB1 d hs
  · exact stepAt_sB2 d hs
  · exact stepAt_stB d hs
  · exact stepAt_bB d hs
  · exact stepAt_arrB d hs
  · exact stepAt_bar d hs
  · exact stepAt_exit d hs

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's store address words as workspace offsets

For slot `s` of the ring and lane `t % 32` of the warp (`t = tidOf L g`), the coordinate pair's
word `pairW` plus `221728` is the workspace byte `221728 + 256 s + 8 (t % 32)` (`pair_loc`) and
the validity byte's word `byteW` plus `221696` is `221696 + 8 s + (t % 32) / 4` (`byte_loc`): the
shared base is below `2 ^ 32 - 222952` (`sharedBase_lt`), so no sum wraps. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- **The coordinate pair's store address.** -/
theorem pair_loc (hp : Pre P L m) (c : IxCtl) :
    smLoc L g (pairW L g c) 221728 =
      wsLoc L (g / L.block) (221728 + 256 * c.slot.val + 8 * (tidOf L g % 32)) := by
  have hS := sharedBase_lt hp
  have ht := tidOf_lt hp g
  simp only [smLoc, wsLoc, Loc.mk.injEq, true_and]
  rcases c with ⟨l0, l1, cnt, neg, ⟨s, hs⟩, par, xb, xn, wpos, aptr, xa⟩
  simp only [pairW, ixRowB, ixLane, ixSlotW, tw, sbw, add32, shl, andi, r32, i32, truncBits]
  interval_cases s <;> address_arith <;> omega

/-- **The validity byte's store address.** -/
theorem byte_loc (hp : Pre P L m) (c : IxCtl) :
    smLoc L g (byteW L g c) 221696 =
      wsLoc L (g / L.block) (221696 + 8 * c.slot.val + tidOf L g % 32 / 4) := by
  have hS := sharedBase_lt hp
  have ht := tidOf_lt hp g
  simp only [smLoc, wsLoc, Loc.mk.injEq, true_and]
  rcases c with ⟨l0, l1, cnt, neg, ⟨s, hs⟩, par, xb, xn, wpos, aptr, xa⟩
  simp only [byteW, ixSlotB, ixLane, ixSlotW, tw, sbw, add32, shl, shru, andi, r32, i32,
    truncBits]
  interval_cases s <;> address_arith <;> omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The tags of the index warp's data registers by program counter

The control machine states the control registers exactly (`ixFacts`); the data registers (the pair
words, the shuffle words, the coordinates and the validity bits: `ixData`) are not stated. The
strict index proof keeps them defined by an invariant of the concrete state, `QT ixQt`
(`Lemmas/V5/Cert/TypedRun.lean`): the live data registers at `pc` hold the tags `ixQt pc`.

* a predicate register (id below 139) holds a predicate, a register of id 3000 and above (the
  64-bit addresses) 64 bits, any other data register 32 bits;
* the page sizes `%r497` and `%r502` are divisors (`div.u32` at pcs 2432, 2435 and 2520, 2523):
  `%r497` is nonzero from its load (`Pre.pagePos`) while it is live, `%r502` from the extra
  branch at pc 2503, from pc 2504 (`Pre.extraPos`: the extra loop is reached only when the extra
  length, hence `extra_topk`, is positive; the branch's fall-through proves it from the state's
  facts, `typedBranchWithFacts`). The jump at pc 2498 skips the first pair's load (pc 2501) and the
  states at pcs 2502 and 2503 may have no extra loop to come. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX
open PTX.V5.Cert (VTag EnvTyped)

/-- The tag of a data register by its id. -/
@[expose]
def ixTag (r : Nat) : VTag :=
  if r < 139 then .pred else if 3000 ≤ r then .bits 64 else .bits 32

/-- The divisors' nonzero tags at `pc`: `%r497` while live from its load, `%r502` while live in the
extra loop. -/
@[expose]
noncomputable def ixNz (pc : Nat) : TagEnv :=
  (if 2350 ≤ pc ∧ (Regs.liveBefore pc).contains 497 then [(497, .nonzero 32)] else []) ++
  (if 2504 ≤ pc ∧ (Regs.liveBefore pc).contains 502 then [(502, .nonzero 32)] else [])

/-- **The tags the index warp's registers hold before `pc`**: its live data registers, and the
divisors' nonzero tags. -/
@[expose]
noncomputable def ixQt (pc : Nat) : TagEnv :=
  ((Regs.liveBefore pc).filter fun r => !ixCtl r).map (fun r => (r, ixTag r)) ++ ixNz pc

/-- At the warp's entry no data register is live. -/
theorem ixQt_entry : ixQt 2332 = [] := by
  decide +kernel

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's block counts

The code's three counts of two length words `l0`, `l1` (`Lib/IndexVal.lean`): the main cache's
blocks `ixNmain l0` (`nMain`, between 1 and `2 ^ 25`: the padded length is at least 64), the
total `ixNblk l0 l1` and the main loop's `ixNmin l0 l1`, the signed minimum. The total is the
CTA's block count `roundsOf l0 l1` (`Lib/Rounds.lean`) when the padded total is at least 64
(`nblk_pos`); otherwise it is not positive as a signed word, so the main loop is skipped and the
extra loop's test fails at once (`nblk_zero`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- **The main cache's block count** of a length word. -/
@[expose]
def nMain (l0 : BitVec 64) : Nat := (ixNmain l0).toNat

/-- The main loop's block count: the smaller of the main cache's and the total. -/
abbrev nMin (l0 l1 : BitVec 64) : Nat := min (nMain l0) (roundsOf l0 l1)

private theorem trunc_lt (x : BitVec 64) : (truncBits 32 x).toNat < 2 ^ 32 := by
  simp only [truncBits, BitVec.toNat_ofNat]; omega

/-- A 32-bit word whose signed value is above 64 lies between 64 and `2 ^ 31`. -/
private theorem gt64 {x : BitVec 64} (hx : x.toNat < 2 ^ 32)
    (h : PTX.compare .gt .s 32 x (r32 (i32 64)) = true) : 64 < x.toNat ∧ x.toNat < 2 ^ 31 := by
  have h64 : r32 (i32 64) = W 64 := by decide
  rw [h64] at h
  simp only [PTX.compare, toSigned, toNat_W (show 64 < 2 ^ 64 by omega),
    decide_eq_true_eq] at h
  split_ifs at h <;> omega

/-- **The main cache's blocks**: between 1 and `2 ^ 25`. -/
theorem nMain_bnd (l0 : BitVec 64) :
    1 ≤ nMain l0 ∧ nMain l0 < 2 ^ 25 ∧ ixNmain l0 = W (nMain l0) := by
  refine ⟨?_, ?_, eq_W _⟩ <;>
  · have hv : 64 ≤ (ixMax l0).toNat ∧ (ixMax l0).toNat < 2 ^ 31 := by
      simp only [ixMax, max32]
      split
      · rename_i h
        have := gt64 (x := r32 (ixPad l0)) (trunc_lt _) h
        omega
      · decide
    have hm : ixMax l0 = W (ixMax l0).toNat := eq_W _
    unfold nMain ixNmain
    rw [hm, shru_int (by omega) (by omega) (by omega)]
    simp only [Int.reduceToNat, Nat.reducePow]
    rw [toNat_W (by omega)]
    omega

/-- The total word of two lengths. -/
theorem tot_eq (l0 l1 : BitVec 64) : ixTot l0 l1 = totL l0 l1 := rfl
theorem nblk_eq (l0 l1 : BitVec 64) : ixNblk l0 l1 = nblkL l0 l1 := rfl

/-- A 32-bit word whose signed value is at least 64. -/
private theorem sge64 {a : Nat} (hx : a < 2 ^ 32) (h : scmpi .lt .s (W a) 64 = false) :
    64 ≤ a ∧ a < 2 ^ 31 := by
  have h64 : (i32 64) = W 64 := by decide
  simp only [scmpi, PTX.compare, r32_W hx, h64, toSigned, toNat_W (show a < 2 ^ 64 by omega),
    toNat_W (show 64 < 2 ^ 64 by omega), decide_eq_false_iff_not] at h
  split_ifs at h <;> omega

/-- **A padded total of at least 64**: the total is the block count, between 1 and `2 ^ 25`. -/
theorem nblk_pos {l0 l1 : BitVec 64} (h : scmpi .lt .s (totL l0 l1) 64 = false) :
    1 ≤ roundsOf l0 l1 ∧ roundsOf l0 l1 < 2 ^ 25 ∧ ixNblk l0 l1 = W (roundsOf l0 l1) := by
  have hx : (totL l0 l1).toNat < 2 ^ 32 := trunc_lt _
  have ht : totL l0 l1 = W (totL l0 l1).toNat := eq_W _
  have hb : 64 ≤ (totL l0 l1).toNat ∧ (totL l0 l1).toNat < 2 ^ 31 := by
    rw [ht] at h
    generalize (totL l0 l1).toNat = a at h hx ⊢
    exact sge64 hx h
  have hn : nblkL l0 l1 = W ((totL l0 l1).toNat / 64) := by
    unfold nblkL
    rw [ht]
    w32_norm
  have hR : roundsOf l0 l1 = (totL l0 l1).toNat / 64 := by
    simp only [roundsOf, h, Bool.false_eq_true, ↓reduceIte, hn]
    exact toNat_W (by omega)
  rw [hR, nblk_eq, hn]
  exact ⟨by omega, by omega, rfl⟩

/-- An arithmetic shift of a negative word stays negative. -/
private theorem shrs_neg {b : Nat} (h1 : 2 ^ 31 ≤ b) (h2 : b < 2 ^ 32) (k : Nat) (hk : k < 32) :
    2 ^ 31 ≤ (shrs (W b) k).toNat := by
  have hs : toSigned 32 (r32 (W b)) = (b : Int) - 2 ^ 32 := by
    simp only [toSigned, r32_W h2, toNat_W (show b < 2 ^ 64 by omega)]
    simp only [show b % 2 ^ 32 = b by omega, show ¬ b < 2 ^ (32 - 1) by omega, ↓reduceIte]
  have hi : (i32 (k : Int)).toNat = k := by
    simp only [i32, truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
  simp only [shrs]
  rw [hs, hi, Nat.min_eq_left (Nat.le_of_lt hk)]
  simp only [truncBits, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  have hp : (0 : Int) < 2 ^ k := by positivity
  have hq : ((b : Int) - 2 ^ 32) / 2 ^ k < 0 := Int.ediv_neg_of_neg_of_pos (by omega) hp
  have hq2 : -2 ^ 31 ≤ ((b : Int) - 2 ^ 32) / 2 ^ k := by
    rw [Int.le_ediv_iff_mul_le hp]
    have : (1 : Int) ≤ 2 ^ k := by omega
    nlinarith
  omega

/-- The sign word of a negative word. -/
private theorem shrs31_neg {b : Nat} (h1 : 2 ^ 31 ≤ b) (h2 : b < 2 ^ 32) :
    shrs (W b) 31 = W (2 ^ 32 - 1) := by
  have hs : toSigned 32 (r32 (W b)) = (b : Int) - 2 ^ 32 := by
    simp only [toSigned, r32_W h2, toNat_W (show b < 2 ^ 64 by omega)]
    simp only [show b % 2 ^ 32 = b by omega, show ¬ b < 2 ^ (32 - 1) by omega, ↓reduceIte]
  have hi : (i32 (31 : Int)).toNat = 31 := by decide
  simp only [shrs]
  rw [hs, hi]
  apply BitVec.eq_of_toNat_eq
  have hq : ((b : Int) - 2 ^ 32) / 2 ^ min 31 32 = -1 := by
    show ((b : Int) - 2 ^ 32) / 2147483648 = -1
    omega
  rw [hq]
  decide

/-- **A padded total below 64**: the total is not positive as a signed word, so the main loop's
test `< 1` holds and the extra loop's test `xb ≥ total` holds for the main cache's blocks. -/
theorem nblk_zero {l0 l1 : BitVec 64} (h : scmpi .lt .s (totL l0 l1) 64 = true) :
    roundsOf l0 l1 = 0 ∧ scmpi .lt .s (ixNmin l0 l1) 1 = true ∧
      scmp .ge .s (W (nMain l0)) (ixNblk l0 l1) = true := by
  obtain ⟨hm1, hm2, hm⟩ := nMain_bnd l0
  refine ⟨by simp only [roundsOf, h, ↓reduceIte], ?_⟩
  have hx : (totL l0 l1).toNat < 2 ^ 32 := trunc_lt _
  have ht : totL l0 l1 = W (totL l0 l1).toNat := eq_W _
  -- the total's word `v`: 0, or a negative word
  obtain ⟨v, hv, hneg⟩ : ∃ v, ixNblk l0 l1 = W v ∧ (v = 0 ∨ 2 ^ 31 ≤ v ∧ v < 2 ^ 32) := by
    rw [nblk_eq]
    unfold nblkL
    generalize (totL l0 l1).toNat = a at ht hx
    rw [ht]
    by_cases ha : a < 2 ^ 31
    · have ha64 : a < 64 := by
        rw [ht] at h
        simp only [scmpi, PTX.compare, r32_W hx, toSigned, toNat_W (show a < 2 ^ 64 by omega),
          decide_eq_true_eq] at h
        have : (i32 64) = W 64 := by decide
        simp only [this, toNat_W (show 64 < 2 ^ 64 by omega)] at h
        split_ifs at h <;> omega
      refine ⟨0, ?_, .inl rfl⟩
      w32_norm
    · rw [shrs31_neg (by omega) hx]
      have h63 : shru (W (2 ^ 32 - 1)) 26 = W 63 := by w32_norm
      rw [h63, add32_Wm]
      generalize hb : (a % 2 ^ 32 + 63 % 2 ^ 32) % 2 ^ 32 = b
      by_cases hb2 : b < 2 ^ 31
      · refine ⟨0, ?_, .inl rfl⟩
        w32_norm
      · refine ⟨_, eq_W _, .inr ⟨shrs_neg (by omega) (by omega) 6 (by omega), trunc_lt _⟩⟩
  rw [hv]
  have hM := hm1
  rcases hneg with rfl | ⟨hv1, hv2⟩
  · simp only [ixNmin, hm, hv]
    w32_norm
    simp
  · have hmn : min32 (W (nMain l0)) (W v) = W v := by
      simp only [min32, r32_W hv2, r32_W (show nMain l0 < 2 ^ 32 by omega), PTX.compare, toSigned,
        toNat_W (show v < 2 ^ 64 by omega), toNat_W (show nMain l0 < 2 ^ 64 by omega),
        Nat.reduceSub, Nat.reducePow, decide_eq_true_eq]
      split_ifs <;> first | rfl | omega
    simp only [ixNmin, hm, hv, hmn]
    have h1 : (i32 1) = W 1 := by decide
    simp only [scmpi, scmp, PTX.compare, r32_W hv2, r32_W (show nMain l0 < 2 ^ 32 by omega), h1,
      toSigned, toNat_W (show v < 2 ^ 64 by omega), toNat_W (show nMain l0 < 2 ^ 64 by omega),
      toNat_W (show 1 < 2 ^ 64 by omega), Nat.reduceSub, Nat.reducePow]
    split_ifs <;> simp <;> omega

/-- A positive block count: the padded total is at least 64. -/
theorem tot_of_pos {l0 l1 : BitVec 64} (h : 0 < roundsOf l0 l1) :
    scmpi .lt .s (totL l0 l1) 64 = false := by
  cases ht : scmpi .lt .s (totL l0 l1) 64
  · rfl
  · simp [roundsOf, ht] at h

/-- **The main loop's count word** for a positive block count. -/
theorem nmin_pos {l0 l1 : BitVec 64} (h : 0 < roundsOf l0 l1) :
    ixNblk l0 l1 = W (roundsOf l0 l1) ∧ ixNmin l0 l1 = W (nMin l0 l1) := by
  obtain ⟨-, hr2, hr⟩ := nblk_pos (tot_of_pos h)
  obtain ⟨-, hm2, hm⟩ := nMain_bnd l0
  refine ⟨hr, ?_⟩
  simp only [ixNmin, hm, hr]
  exact min32_W (by omega) (by omega)

/-- **The main loop is skipped only for no block.** -/
theorem r_zero {l0 l1 : BitVec 64} (h : scmpi .lt .s (ixNmin l0 l1) 1 = true) :
    roundsOf l0 l1 = 0 ∧ scmp .ge .s (W (nMain l0)) (ixNblk l0 l1) = true := by
  cases ht : scmpi .lt .s (totL l0 l1) 64
  · obtain ⟨hr1, hr2, -⟩ := nblk_pos ht
    obtain ⟨hm1, hm2, -⟩ := nMain_bnd l0
    rw [(nmin_pos (by omega)).2] at h
    simp only [nMin] at h
    w32_norm at h
    simp only [decide_eq_true_eq] at h
    exfalso
    omega
  · obtain ⟨h1, -, h3⟩ := nblk_zero ht
    exact ⟨h1, h3⟩

/-- **The block count is below `2 ^ 25`.** -/
theorem rounds_lt (l0 l1 : BitVec 64) : roundsOf l0 l1 < 2 ^ 25 := by
  cases ht : scmpi .lt .s (totL l0 l1) 64
  · exact (nblk_pos ht).2.1
  · rw [(nblk_zero ht).1]; decide

/-- The negation of a word. -/
theorem neg32_W {a : Nat} (ha : a < 2 ^ 32) : neg32 (W a) = W ((2 ^ 32 - a) % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [neg32, r32, truncBits, W, BitVec.toNat_ofNat, BitVec.toNat_neg]
  omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's block counts are the data's

-- domain: valid-rows

For a length word `W a` (`a + 63 < 2 ^ 31`) the main cache's block count `nMain` is the data's
`numOrigBlocks a` (`nMain_val`); the loops' blocks (`roundsOf`, `rounds_val`) are the data's
`totalBlocks`. With the lengths at most the index arrays' widths, which are whole blocks, the
blocks of the main cache fill at most `topk` slots (`blocks_main_le`) and those of the extra cache
at most `extra_topk` (`blocks_extra_le`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof FlashMlaSparseDecodeH64
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-- **The main cache's block count of a length word.** -/
theorem nMain_val {a : Nat} (h : a + 63 < 2 ^ 31) : nMain (W a) = numOrigBlocks a := by
  have hA := padL_W h
  have ha := Nat.div_mul_le_self (a + 64 - 1) 64
  have ha' := Nat.lt_div_mul_add (a := a + 64 - 1) (b := 64) (by norm_num)
  have hE : a + 63 - (a + 63) % 64 = (a + 64 - 1) / 64 * 64 := by omega
  have hm : ixMax (W a) = W (max ((a + 64 - 1) / 64 * 64) 64) := by
    show max32 (padL (W a)) (i32 64) = _
    rw [hA, hE, show i32 64 = W 64 by decide]
    exact max32_W (by omega) (by norm_num)
  unfold nMain ixNmain
  rw [hm, shru_int (by omega) (by norm_num) (by norm_num)]
  simp only [Int.reduceToNat, Nat.reducePow]
  rw [toNat_W (by omega)]
  simp only [numOrigBlocks, origPadded, ceilToMultiple, topkBlock]

/-- **The main cache's blocks fit the index array's row.** -/
theorem blocks_main_le {len t : Nat} (hl : len ≤ t) (hd : t % 64 = 0) (hp : 0 < t) :
    64 * numOrigBlocks len ≤ t := by
  simp only [numOrigBlocks, origPadded, ceilToMultiple, topkBlock]
  omega

/-- **The extra cache's blocks fit the extra index array's row.** -/
theorem blocks_extra_le {a b t : Nat} (hl : b ≤ t) (hd : t % 64 = 0) :
    64 * (totalBlocks a b - numOrigBlocks a) ≤ t := by
  simp only [totalBlocks, numOrigBlocks, origPadded, ceilToMultiple, topkBlock]
  omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's length loads read the row's words

-- domain: consistent

The event an index state at a length load fires (`Index.Nc`'s `ix_topk`, `ix_extra`) is the `.nc`
read of the four bytes of the row's word (`topk_read`, `extra_read`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}
  {d : D} {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-- **The top-k length load reads the row's word.** -/
theorem topk_read (hp : Pre P L m) {x : Nat} (hx : P.topkLenBase = some x)
    (hs : d.site = .lenA) (hat : (sites P L g).AtD d t) (hi : (sites P L g).inv d)
    (hc : kernel.code[(sites P L g).pc d]? = some ins)
    (hf : Fires ((sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ bs, ReadsLaunchWord e (x + 4 * ctaidY L g) bs := by
  obtain ⟨-, hal, hrange⟩ := hp.topkLenAddressable x hx
  obtain ⟨hpc, hsub, -, -, hF⟩ := hat
  have hpd : (sites P L g).pc d = 2360 := by simp [hs, IxSite.pc]
  rw [hpd] at hc hf
  rw [show d.site.pc = _ from hpd] at hpc
  have hreg := holds_mem hF (mem_factsFrom (r := 3023) (by rw [hs]; decide))
  simp only [ixVal, ixVals, ixLoop, ixSetup, List.lookup, List.cons_append, List.nil_append, hx,
    Option.getD_some] at hreg
  norm_num at hreg
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_35)
  have hs0 : t.sub = 0 := by
    have h1 : d.el < d.site.elems := hi
    rw [hs] at h1
    simp only [IxSite.elems] at h1
    rw [hsub]
    show d.el = 0
    omega
  exact len_read hp hrange hal hpc hs0 hreg (by decide) hf

/-- **The extra length load reads the row's word.** -/
theorem extra_read (hp : Pre P L m) {x : Nat} (hx : P.extraTopkLenBase = some x)
    (hs : d.site = .lenB) (hat : (sites P L g).AtD d t) (hi : (sites P L g).inv d)
    (hc : kernel.code[(sites P L g).pc d]? = some ins)
    (hf : Fires ((sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ bs, ReadsLaunchWord e (x + 4 * ctaidY L g) bs := by
  obtain ⟨-, hal, hrange⟩ := hp.extraTopkLenAddressable x hx
  obtain ⟨hpc, hsub, -, -, hF⟩ := hat
  have hpd : (sites P L g).pc d = 2365 := by simp [hs, IxSite.pc]
  rw [hpd] at hc hf
  rw [show d.site.pc = _ from hpd] at hpc
  have hreg := holds_mem hF (mem_factsFrom (r := 3025) (by rw [hs]; decide))
  simp only [ixVal, ixVals, ixLoop, ixSetup, List.lookup, List.cons_append, List.nil_append, hx,
    Option.getD_some] at hreg
  norm_num at hreg
  obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_load_36)
  have hs0 : t.sub = 0 := by
    have h1 : d.el < d.site.elems := hi
    rw [hs] at h1
    simp only [IxSite.elems] at h1
    rw [hsub]
    show d.el = 0
    omega
  exact len_read hp hrange hal hpc hs0 hreg (by decide) hf

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's two length loads read the row's lengths

-- domain: consistent

At a length load whose pointer is set, the state's event is the `.nc` read of the row's four
bytes (`len_read`, `Lib/LenRead.lean`); in a consistent execution it returns the row's length
word (`rebuild_topk`, `rebuild_extra`), so the machine continues with that word (`ix_topk`,
`ix_extra`), as the TMA warp's (`Tma/Nc.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

section
variable {X : Execution} {i : EvId} {d : D} {t : TState} {ins : Instr} {e : Event}
  {o : Option TState}
  (hp : Pre P L m) (hX : Consistent L kernel Assumptions.all m X) (hget : X.get i = some e)
  (hat : (sites P L g).AtD d t) (hi : (sites P L g).inv d)
  (hc : kernel.code[(sites P L g).pc d]? = some ins)
  (hf : Fires ((sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o)
include hp hX hget hat hi hc hf

/-- **The top-k length load continues with the row's length.** -/
theorem ix_topk (hptr : eqz64 (pw8 (P.topkLenBase.getD 0)) = false) (hs : d.site = .lenA) :
    succ P L g d e =
      some (some (ofC (ixAfterA P { d.c with l0 := W (P.topkLen (ctaidY L g)) }))) := by
  obtain ⟨x, hx⟩ := len_ptr hptr
  obtain ⟨bs, hk, hpcE⟩ := topk_read hp hx hs hat hi hc hf
  have hr := rebuild_topk hp hX (ctaid_lt hp g).2 hx hget ⟨hk, hpcE⟩
  simp [succ, hs, lenNext, ncWordNext, hk, hr, b32, W]

/-- **The extra length load continues with the row's length.** -/
theorem ix_extra (hptr : eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false)
    (hs : d.site = .lenB) :
    succ P L g d e =
      some (some (ofC (ixLens { d.c with l1 := W (P.extraTopkLen (ctaidY L g)) }))) := by
  obtain ⟨x, hx⟩ := len_ptr hptr
  obtain ⟨bs, hk, hpcE⟩ := extra_read hp hx hs hat hi hc hf
  have hr := rebuild_extra hp hX (ctaid_lt hp g).2 hx hget ⟨hk, hpcE⟩
  simp [succ, hs, lenNext, ncWordNext, hk, hr, b32, W]

end

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's shuffles send the words their facts name

A good state at one of the index warp's four shuffle sites holds the word the shuffle sends in its
operand register as a fact (`ixVal`: `%r606`, `%r609`, `%r645`, `%r648`, the `cvt.s32.s8` of the
lane's validity bits and of the first received word's `or`), so the shuffle event it fires sends
that word (`fires_shfl_regv`), a 32-bit one (`ix_sendBits`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.V5.Cert (VTag EnvTyped)

/-- The register a shuffle site sends. -/
@[expose]
def sendReg : IxSite → Nat
  | .sA1 => 606
  | .sA2 => 609
  | .sB1 => 645
  | _ => 648

/-- The butterfly distance of a shuffle site. -/
@[expose]
def sendDist : IxSite → Nat
  | .sA1 | .sB1 => 1
  | _ => 2

set_option maxRecDepth 100000 in
/-- **The event a shuffle site of the index warp fires sends the word of its operand's fact**,
a full-warp butterfly of the site's distance. -/
theorem ix_shflSends {P : Params} {L : Launch} {g : Nat} {c : IxCtl} {s : IxSite} {t : TState}
    {ins : Instr} {e : Event} {o : Option TState}
    (hBlock : L.block % 32 = 0) (hF : Holds t.regs (ixFacts P L g c s))
    (hs : s = .sA1 ∨ s = .sA2 ∨ s = .sB1 ∨ s = .sB2) (hc : kernel.code[s.pc]? = some ins)
    (hf : Fires s.pc (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ recv ok,
      e = ⟨s.pc, .shfl .bfly (ixVal P L g c (sendReg s)) (sendDist s) 31 recv ok⟩ := by
  rcases hs with rfl | rfl | rfl | rfl
  · have hreg := holds_mem hF (mem_factsFrom (r := 606) (by decide +kernel))
    obtain ⟨recv, ok, hEvent, _⟩ := V5.site_shfl (p := some 27) (d := 607)
      (a := .reg 606) (b := .imm 1) (c := .imm 31) (mask := .imm (-1))
      hc Shard4.code_shfl_3 rfl rfl hBlock (V5.Step.readValue_reg hreg) rfl rfl rfl hf
    exact ⟨recv, ok, hEvent⟩
  · have hreg := holds_mem hF (mem_factsFrom (r := 609) (by decide +kernel))
    obtain ⟨recv, ok, hEvent, _⟩ := V5.site_shfl (p := some 28) (d := 610)
      (a := .reg 609) (b := .imm 2) (c := .imm 31) (mask := .imm (-1))
      hc Shard4.code_shfl_4 rfl rfl hBlock (V5.Step.readValue_reg hreg) rfl rfl rfl hf
    exact ⟨recv, ok, hEvent⟩
  · have hreg := holds_mem hF (mem_factsFrom (r := 645) (by decide +kernel))
    obtain ⟨recv, ok, hEvent, _⟩ := V5.site_shfl (p := some 42) (d := 646)
      (a := .reg 645) (b := .imm 1) (c := .imm 31) (mask := .imm (-1))
      hc Shard4.code_shfl_5 rfl rfl hBlock (V5.Step.readValue_reg hreg) rfl rfl rfl hf
    exact ⟨recv, ok, hEvent⟩
  · have hreg := holds_mem hF (mem_factsFrom (r := 648) (by decide +kernel))
    obtain ⟨recv, ok, hEvent, _⟩ := V5.site_shfl (p := some 43) (d := 649)
      (a := .reg 648) (b := .imm 2) (c := .imm 31) (mask := .imm (-1))
      hc Shard4.code_shfl_6 rfl rfl hBlock (V5.Step.readValue_reg hreg) rfl rfl rfl hf
    exact ⟨recv, ok, hEvent⟩

/-- The word a shuffle site sends is a 32-bit one. -/
theorem ix_sendBits {P : Params} {L : Launch} {g : Nat} (c : IxCtl) {s : IxSite}
    (hs : s = .sA1 ∨ s = .sA2 ∨ s = .sB1 ∨ s = .sB2) :
    ∃ y, ixVal P L g c (sendReg s) = .bits 32 y := by
  rcases hs with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's events by pc class

An event of a state of the role (no undefined behaviour, at a pc of the role's code) is a poll of
a slot of `valid_coord_free` of the lane's CTA at pc 2446 (main loop) or 2534 (extra loop), named
barrier 12 at pc 2585, or neither a poll nor an exit (`ev_class`). The code at a wait site is an
acquiring poll (`wait_op`). -/

/-! # The index warp's polls by state

A state's event is a poll only at the two waits on `valid_coord_free` (`evK_wait_site`), and two
polls of one state name the same object with the same parity (`evK_wait_det`): the progress row
of the role (`Common/Export.lean`) reads the blocker of a waiting lane from its next event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof

noncomputable section

variable {L : Launch} {g : Nat}

/-- **A poll is fired only at a wait site.** -/
theorem evK_wait_site {d : D} {e : Event} {l : Loc} {q : Nat} {ok a : Bool} {sc : MbarScope}
    (h : EvK P L g d e) (hk : e.kind = .wait l q ok a sc) : d.site = .wA ∨ d.site = .wB := by
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  unfold EvK at h
  cases hs : d.site <;> simp [hs, NcEv, NcAt, PollEv, ShflEv, StoreEv] at h ⊢

/-- **Two polls of one state name one object with one parity.** -/
theorem evK_wait_det {d : D} {e e' : Event} {l l' : Loc} {q q' : Nat} {ok ok' a a' : Bool}
    {sc sc' : MbarScope} (h : EvK P L g d e) (h' : EvK P L g d e')
    (hk : e.kind = .wait l q ok a sc) (hk' : e'.kind = .wait l' q' ok' a' sc') :
    l' = l ∧ q' = q := by
  have hw := evK_wait_site h hk
  obtain ⟨pc, kd⟩ := e
  obtain ⟨pc', kd'⟩ := e'
  simp only at hk hk'
  subst hk hk'
  unfold EvK at h h'
  rcases hw with hs | hs <;> simp only [hs, PollEv] at h h' <;>
    obtain ⟨_, h⟩ | ⟨_, h⟩ := h <;> obtain ⟨_, h'⟩ | ⟨_, h'⟩ := h' <;>
    simp only [Kind.wait.injEq, reduceCtorEq] at h h' <;>
    exact ⟨h'.1.trans h.1.symm, h'.2.1.trans h.2.1.symm⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {e : Event}

/-- The pc classes of the role's events. -/
@[expose]
def PcClass (L : Launch) (g : Nat) (e : Event) : Prop :=
  (e.pc = 2446 ∧ ∃ b q ok, e.kind = .wait (MbarRow.loc L g (.coordFree b)) q ok true .cta) ∨
    (e.pc = 2534 ∧ ∃ b q ok, e.kind = .wait (MbarRow.loc L g (.coordFree b)) q ok true .cta) ∨
    (e.pc = 2585 ∧ e.kind = .bar 12 none .sync) ∨
    ((∀ l q ok a sc, e.kind ≠ .wait l q ok a sc) ∧ e.kind ≠ .exit)

/-- An event that neither polls nor exits is in the last class. -/
theorem iPcClass_other {pc : Nat} {kd k' : Kind} (h : kd = k')
    (h1 : ∀ l q ok a sc, k' ≠ .wait l q ok a sc := by simp) (h2 : k' ≠ .exit := by simp) :
    PcClass L g ⟨pc, kd⟩ :=
  .inr (.inr (.inr ⟨h ▸ h1, h ▸ h2⟩))

/-- **The event of an index state by its pc class.** -/
theorem ev_class (hp : Pre P L m) {d : D} (hev : Ev P L g d e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc0 : e.pc < 2587) : PcClass L g e := by
  obtain ⟨hpc, hk⟩ := hev
  obtain ⟨site, el, ac, c⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hk hub ⊢
  subst hpc
  unfold EvK at hk
  cases site with
  | wA | wB =>
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · first
      | exact .inl ⟨rfl, c.slot, _, ok, hk.trans (by rw [free_loc hp])⟩
      | exact .inr (.inl ⟨rfl, c.slot, _, ok, hk.trans (by rw [free_loc hp])⟩)
    · exact absurd hk (hub f)
  | bar => exact .inr (.inr (.inl ⟨rfl, hk⟩))
  | exit => simp [IxSite.pc] at hpc0
  | arrA | arrB => exact iPcClass_other hk
  | lenA | lenB =>
    rcases hk with ⟨_, _, hk⟩ | ⟨f, hk⟩
    · exact iPcClass_other hk
    · exact absurd hk (hub f)
  | pre | pf | xpre | xpf =>
    rcases hk with ⟨_, _, hk, -⟩ | ⟨f, hk⟩
    · exact iPcClass_other hk
    · exact absurd hk (hub f)
  | sA1 | sA2 | sB1 | sB2 =>
    rcases hk with ⟨_, _, _, _, _, hk⟩ | ⟨f, hk⟩
    · exact iPcClass_other hk
    · exact absurd hk (hub f)
  | stA | stB | bA | bB =>
    rcases hk with ⟨_, _, hk, -⟩ | ⟨f, hk⟩
    · exact iPcClass_other hk
    · exact absurd hk (hub f)

/-- **The code at a wait site is an acquiring poll.** -/
theorem wait_op {d : D} (hw : d.site = .wA ∨ d.site = .wB) :
    ∀ ins, kernel.code[d.site.pc]? = some ins → VProgress.waitOp ins.op = true := by
  intro ins hc
  rcases hw with h | h <;> rw [h] at hc
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_mbarWait_11)
    rfl
  · obtain rfl := Option.some.inj (hc.symm.trans Shard4.code_mbarWait_12)
    rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The strict index walks: the tactics

The index warp's walks (`Lib/IndexWalk.lean`, `Index/Walk.lean`) restated as strict segments
(`TagPath`) under the tag invariant `QT ixQt` (`Index/StrictQt.lean`): no dead alternative, the
registers the data stretches read are tagged. A strict walk takes the plain-stretch hypotheses
`hN`, `hS` (`Index/StrictPlain.lean`) as variables.

* `ixq_seg`: a control segment between two tables' facts (`typed_ctl_seg`).
* `ixq_br`: cut at the branch at `pc` on predicate `p` of value `x`. -/

/-! # No assumption touches the index warp's plain stretches

`PlainRules`/`PlainSegs` for `Assumptions.all` over the index warp's pcs `2332`–`2599`:
the typed crossing (`Lemmas/V5/Cert/TypedRun.lean`) needs that no assumption's local rule takes an
integer, move or integer conversion instruction there, and that no assumption takes a segment. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof Assumptions
open PTX.V5.Cert (VTag EnvTyped)

variable {L : Launch} {g : Nat}

private theorem indexLocalOp_shape {op : Op} (h : indexLocalOp op = true) :
    (∃ i, op = .int i) ∨ (∃ m, op = .move m) ∨ (∃ c k w, op = .cvt c ∧ c.dst = .int k w) := by
  cases op <;> simp_all [indexLocalOp]
  rename_i c
  cases hdst : c.dst <;> simp_all

private theorem float_none {op : Op}
    (h : (∃ i, op = .int i) ∨ (∃ m, op = .move m) ∨ (∃ c k w, op = .cvt c ∧ c.dst = .int k w)) :
    Assumption.FloatForm.ofOp op = none ∧ Assumption.ApproxForm.ofOp op = none := by
  rcases h with ⟨i, rfl⟩ | ⟨m, rfl⟩ | ⟨c, k, w, rfl, hd⟩
  · simp [Assumption.FloatForm.ofOp, Assumption.ApproxForm.ofOp]
  · simp [Assumption.FloatForm.ofOp, Assumption.ApproxForm.ofOp]
  · simp [Assumption.FloatForm.ofOp, Assumption.ApproxForm.ofOp, CvtInstr.widenF16?,
      CvtInstr.packF16?, hd]

/-- The pcs of the index warp's stretch are no site of a pc-gated assumption. -/
private theorem pc_free : (List.range 268).all (fun i =>
    !paramAdds.contains (2332 + i) && !prefetchTensorMapSites.contains (2332 + i) &&
    !sharedBitsSites.contains (2332 + i) && (deadPackWords (2332 + i)).isNone &&
    (peerPack (2332 + i)).isNone) = true := by
  decide +kernel

private theorem pc_free_of {pc : Nat} (ha : 2332 ≤ pc) (hb : pc < 2600) :
    paramAdds.contains pc = false ∧ prefetchTensorMapSites.contains pc = false ∧
    sharedBitsSites.contains pc = false ∧ deadPackWords pc = none ∧ peerPack pc = none := by
  have h := List.all_eq_true.mp pc_free (pc - 2332) (List.mem_range.mpr (by omega))
  rw [show 2332 + (pc - 2332) = pc by omega] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  tauto

theorem plainRules_index : PlainRules Assumptions.all L g 2332 2600 := by
  intro t ha hb op hop x hx
  have hs := indexLocalOp_shape hop
  obtain ⟨hf, hap⟩ := float_none hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := pc_free_of ha hb
  simp only [Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Assumption.idealReal_localRule_none fun f hf' => by simp [hf] at hf'
  · exact Assumption.approxExact_localRule_none fun f hf' => by simp [hap] at hf'
  · rcases hs with ⟨i, rfl⟩ | ⟨m, rfl⟩ | ⟨c, k, w, rfl, hd⟩ <;> rfl
  · rcases hs with ⟨i, rfl⟩ | ⟨m, rfl⟩ | ⟨c, k, w, rfl, hd⟩
    · rfl
    · rfl
    · simp [cvtBf16x2, hd]
  · rcases hs with ⟨i, rfl⟩ | ⟨m, rfl⟩ | ⟨c, k, w, rfl, hd⟩
    · rfl
    · rfl
    · simp [cvtUe8m0, hd]
  · rcases hs with ⟨i, rfl⟩ | ⟨m, rfl⟩ | ⟨c, k, w, rfl, hd⟩ <;> rfl
  · rfl
  · have h1' : t.pc ∉ paramAdds := by simpa using h1
    have h2' : t.pc ∉ prefetchTensorMapSites := by simpa using h2
    simp [paramPointers, h1', h2']
  · rfl
  · have h3' : t.pc ∉ sharedBitsSites := by simpa using h3
    simp [sharedBits, h3', deadPackRule_of_none h4, peerPackRule_of_none h5]
  · rfl

/-- No assumption of the kernel takes a segment at any pc of the stretch. -/
theorem plainSegs_index : PlainSegs Assumptions.all 2332 2600 :=
  fun _ _ _ => noSegments.segFreePc

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.V5.Cert (VTag EnvTyped)

set_option maxRecDepth 100000

/-- The plain-stretch hypotheses of a strict walk. -/
structure Plain (L : Launch) (g : Nat) : Prop where
  rules : PlainRules Assumptions.all L g 2332 2600
  segs : PlainSegs Assumptions.all 2332 2600

theorem Plain.mk' {L : Launch} {g : Nat} : Plain L g := ⟨plainRules_index, plainSegs_index⟩

set_option hygiene false in
/-- A strict control segment of the index warp between two tables' facts. -/
macro "ixq_seg" : tactic => `(tactic| (
  try dsimp only [ixFacts, IxSite.pc, Bool.false_eq_true, ↓reduceIte]
  typed_ctl_seg ixQt, hP.rules, hP.segs))

set_option hygiene false in
/-- Cut the strict segment at the branch at `pc` (code lemma `cb`) on predicate `p` of value `x`,
the facts there the table's for the words `c`; `h` fixes the branch's outcome (`x = b`), so that
the target's tags are checked for that outcome only. -/
macro "ixq_br " pc:term:max p:term:max x:term:max c:term:max cb:term:max " with " h:term:max :
    tactic => `(tactic| (
  refine TagPath.comp (b := $pc) (G := factsFrom (ixLive $pc) (ixVal P L g $c)) (by ixq_seg) ?_
  refine typedSelectFact (r := $p) (x := .pred $x)
    (mem_factsFrom_eq (show $p ∈ ixLive $pc by decide +kernel) rfl) ?_
  refine TagPath.comp (typedBranch _ $cb bra_rule noSegments.segFreePc ?_) ?_
  · rw [($h : _)]; decide +kernel
  rw [($h : _)]))

set_option hygiene false in
/-- The branch at the code lemma `cb` as a strict segment whose predicate fact has the outcome
`h : x = b`. -/
macro "ixq_bra " cb:term:max " with " h:term:max : tactic => `(tactic| (
  refine TagPath.comp (typedBranch _ $cb bra_rule noSegments.segFreePc ?_) ?_
  · (try rw [($h : _)]); decide +kernel
  try rw [($h : _)]))

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's events by state

`shape`: the event a state of the index warp fires is its site's (`Ev.lean`). The loads and
shuffles by their instruction class; the polls, arrivals and stores by the control table's
address and parity registers (`ixLoop`); the arrivals' words are 8-byte aligned (`ready_m8`), so
an arrival does not fault. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The slot's `valid_coord_ready` word is 8-byte aligned. -/
theorem ready_m8 (hp : Pre P L m) (c : IxCtl) :
    (truncBits 32 (truncBits 32 (readyW L c) + BitVec.ofInt 64 0)).toNat % 8 = 0 :=
  wrap_aligned8 (m8_addi (m8_add32 (m8_sbw hp) (m8_shl3 _)) (by decide)) (by decide)

/-- A 32-bit read of a register holding a word. -/
theorem readW {t : TState} {r w : Nat} {x : BitVec 64} (h : t.regs r = some (.bits w x)) :
    readBits L g t 32 (.reg r) = .ok (truncBits 32 x) := by
  simp [readBits, readReg, h, bind, Except.bind, pure, Except.pure]

set_option hygiene false in
/-- Open the shape obligation of the state `d` at the site `hs` names. -/
macro "ix_open" : tactic => `(tactic| (
  obtain ⟨s, el, ac, c⟩ := d
  dsimp only at hs; subst hs
  intro t ins e o hat hi hc hf
  obtain ⟨hpc, hsub, -, -, hF⟩ := hat
  dsimp only [sites, IxSite.pc] at hpc hsub hc hF hf hi ⊢
  obtain rfl := Option.some.inj (hc.symm.trans (by
    first
    | exact Shard5.code_store_49
    | exact Shard5.code_store_50
    | exact Shard5.code_mbarArrive_7
    | cert_code))
  simp only [EvK, NcEv, NcAt, PollEv, ShflEv, StoreEv]))

set_option hygiene false in
/-- A register's fact at an opened site. -/
macro "rg " r:num : term => `(holds_mem hF (mem_factsFrom (r := $r) (by decide +kernel)))

/-- An element of an index pair's load, at its address register's word. -/
theorem shapeAt_pairLd (d : D) {s : IxSite} (hs : d.site = s)
    (hn : s = .pre ∨ s = .pf ∨ s = .xpre ∨ s = .xpf) :
    SiteFires P L g d (EvK P L g d) := by
  rcases hn with rfl | rfl | rfl | rfl <;> ix_open <;>
    change Fires _ (loadTmpl Assumptions.all L g t .global true 32 _ _ 0) e o at hf
  · simpa only [hsub, Nat.reduceDiv] using fires_ncLoad_at (rg 3033) hf
  · simpa only [hsub, Nat.reduceDiv] using fires_ncLoad_at (rg 4029) hf
  · simpa only [hsub, Nat.reduceDiv] using fires_ncLoad_at (rg 3041) hf
  · simpa only [hsub, Nat.reduceDiv] using fires_ncLoad_at (rg 3043) hf

/-- A length's `.nc` load. -/
theorem shapeAt_nc (d : D) {s : IxSite} (hs : d.site = s) (hn : s = .lenA ∨ s = .lenB) :
    SiteFires P L g d (EvK P L g d) := by
  rcases hn with rfl | rfl <;> ix_open <;> exact ncLoad_event hf

private theorem butterflyEvent {L : Launch} {g pc d : Nat} {t : TState} {p : Option Nat}
    {a b c mask : Opnd} {e : Event} {o : Option TState}
    (hf : Fires pc (shflTmpl L g t .bfly d p a b c mask) e o) :
    (∃ av bv cv recv ok, e.kind = .shfl .bfly av bv cv recv ok) ∨ ∃ f, e.kind = .ub f := by
  unfold shflTmpl at hf
  repeat' split at hf
  all_goals first
    | exact .inr ⟨_, congrArg Event.kind hf.1⟩
    | obtain ⟨recv, ok, he, -⟩ := hf
      exact .inl ⟨_, _, _, recv, ok, congrArg Event.kind he⟩

/-- A butterfly shuffle. -/
theorem shapeAt_shfl (d : D) {s : IxSite} (hs : d.site = s)
    (hn : s = .sA1 ∨ s = .sA2 ∨ s = .sB1 ∨ s = .sB2) : SiteFires P L g d (EvK P L g d) := by
  rcases hn with rfl | rfl | rfl | rfl <;> ix_open <;>
  · simp only [eventTmpl, warpTmpl, WarpInstr.rule, List.head?, Option.join] at hf
    exact butterflyEvent hf

/-- A poll of `valid_coord_free[slot]`. -/
theorem shapeAt_wait (d : D) {s : IxSite} (hs : d.site = s) (hn : s = .wA ∨ s = .wB) :
    SiteFires P L g d (EvK P L g d) := by
  rcases hn with rfl | rfl <;> ix_open
  · exact (pollAtWord (by rw [hpc]; decide) (rg 585) (rg 586) hf).imp id
      fun ⟨f, he, _⟩ => ⟨f, he⟩
  · exact (pollAtWord (by rw [hpc]; decide) (rg 623) (rg 624) hf).imp id
      fun ⟨f, he, _⟩ => ⟨f, he⟩

/-- An element of the coordinate pair's store. -/
theorem shapeAt_pair (d : D) {s : IxSite} (hs : d.site = s) (hn : s = .stA ∨ s = .stB) :
    SiteFires P L g d (EvK P L g d) := by
  rcases hn with rfl | rfl <;> ix_open
  · change Fires _ (storeTmpl L g t .shared _ _ 221728 _) e o at hf
    have h := fires_store_el (rg 612) hf
    rw [hsub] at h
    exact h
  · change Fires _ (storeTmpl L g t .shared _ _ 221728 _) e o at hf
    have h := fires_store_el (rg 651) hf
    rw [hsub] at h
    exact h

/-- The validity byte. -/
theorem shapeAt_byte (d : D) {s : IxSite} (hs : d.site = s) (hn : s = .bA ∨ s = .bB) :
    SiteFires P L g d (EvK P L g d) := by
  rcases hn with rfl | rfl <;> ix_open
  · change Fires _ (storeTmpl L g t .shared _ _ 221696 _) e o at hf
    have h := fires_store_el (rg 613) hf
    rw [hsub, show el = 0 by change el < 1 at hi; omega] at h
    exact h
  · change Fires _ (storeTmpl L g t .shared _ _ 221696 _) e o at hf
    have h := fires_store_el (rg 652) hf
    rw [hsub, show el = 0 by change el < 1 at hi; omega] at h
    exact h

/-- An arrival on `valid_coord_ready[slot]`. -/
theorem shapeAt_arr (hp : Pre P L m) (d : D) {s : IxSite} (hs : d.site = s)
    (hn : s = .arrA ∨ s = .arrB) : SiteFires P L g d (EvK P L g d) := by
  rcases hn with rfl | rfl <;> ix_open
  · exact arriveAt (by rw [hpc]; decide) rfl rfl
      (mbarLoc_word (rg 614) (ready_m8 hp c)) hf
  · exact arriveAt (by rw [hpc]; decide) rfl rfl
      (mbarLoc_word (rg 653) (ready_m8 hp c)) hf

/-- Named barrier 12 of the whole CTA. -/
theorem shapeAt_bar (hp : Pre P L m) (d : D) (hs : d.site = .bar) :
    SiteFires P L g d (EvK P L g d) := by
  obtain ⟨s, el, ac, c⟩ := d
  cases hs
  intro t ins e o hat _ hc hf
  have hid : t.regs 659 = some (.bits 32 12) :=
    holds_mem hat.2.2.2.2 (mem_factsFrom (show 659 ∈ ixLive 2585 by decide +kernel))
  have hn : t.regs 660 = some (.bits 32 384) :=
    holds_mem hat.2.2.2.2 (mem_factsFrom (show 660 ∈ ixLive 2585 by decide +kernel))
  change e.kind = .bar 12 none .sync
  simpa [hp.block] using congrArg Event.kind (ReturnV5.indexBar hc hid hn hf).1

/-- The exit. -/
theorem shapeAt_exit (d : D) (hs : d.site = .exit) : SiteFires P L g d (EvK P L g d) := by
  intro t ins e o _ _ hc hf
  have hp : (sites P L g).pc d = 3611 := by
    change d.site.pc = 3611
    rw [hs]
    rfl
  simpa only [EvK, hs] using congrArg Event.kind (ReturnV5.fired hp hc hf).1

/-- The event kind a state of the index warp fires is its site's. -/
theorem shapeK (hp : Pre P L m) : ∀ {d : D}, SiteFires P L g d (EvK P L g d) := by
  intro d
  cases hs : d.site with
  | lenA => exact shapeAt_nc d hs (.inl rfl)
  | lenB => exact shapeAt_nc d hs (.inr rfl)
  | pre => exact shapeAt_pairLd d hs (.inl rfl)
  | pf => exact shapeAt_pairLd d hs (.inr (.inl rfl))
  | xpre => exact shapeAt_pairLd d hs (.inr (.inr (.inl rfl)))
  | xpf => exact shapeAt_pairLd d hs (.inr (.inr (.inr rfl)))
  | wA => exact shapeAt_wait d hs (.inl rfl)
  | wB => exact shapeAt_wait d hs (.inr rfl)
  | sA1 => exact shapeAt_shfl d hs (.inl rfl)
  | sA2 => exact shapeAt_shfl d hs (.inr (.inl rfl))
  | sB1 => exact shapeAt_shfl d hs (.inr (.inr (.inl rfl)))
  | sB2 => exact shapeAt_shfl d hs (.inr (.inr (.inr rfl)))
  | stA => exact shapeAt_pair d hs (.inl rfl)
  | stB => exact shapeAt_pair d hs (.inr rfl)
  | bA => exact shapeAt_byte d hs (.inl rfl)
  | bB => exact shapeAt_byte d hs (.inr rfl)
  | arrA => exact shapeAt_arr hp d hs (.inl rfl)
  | arrB => exact shapeAt_arr hp d hs (.inr rfl)
  | bar => exact shapeAt_bar hp d hs
  | exit => exact shapeAt_exit d hs

/-- **The event a state of the index warp fires is the event of its site, at its pc.** -/
theorem shape (hp : Pre P L m) : ∀ {d : D}, SiteFires P L g d (Ev P L g d) :=
  fun hat hi hc hf => ⟨PTX.Proof.fires_event_pc hf, shapeK hp hat hi hc hf⟩


end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The strict walks through the divisions and the stored coordinates

The strict counterparts (`TagPath (QT ixQt)`) of `ixu_head`, `ixu_xhead` (`Index/WalkHead.lean`) and
`ixu_val`, `ixu_xval` (`Index/WalkVal.lean`): the divisors' nonzero tags are those of `ixQt`
(`%r497`, `%r502`). The checked division preserves those tags. A stored word's `selp` is an
exact `selpRiSeg` piece that touches no tagged register. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.V5.Cert (VTag EnvTyped)

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

/-- The side conditions of a strict piece at `pc`. -/
@[expose]
def QSide (pc : Nat) : Prop :=
  (pc ∉ paramAdds ∧ pc ∉ prefetchTensorMapSites ∧ pc ∉ Assumptions.sharedBitsSites) ∧
    Assumptions.peerPack pc = none ∧ pc + 1 ≤ 2600 ∧ 2332 ≤ pc ∧
    checkLinearFrame ((kernel.code.drop pc).take 1) ((ixQt (pc + 1)).map Prod.fst) = true ∧
    checkTagSubset (ixQt (pc + 1)) (ixQt pc) = true ∧ pc + 1 ≤ kernel.code.length

set_option hygiene false in
/-- Discharge `QSide pc` for a numeral `pc`. -/
macro "qk_side" : tactic => `(tactic| (
  refine ⟨⟨by decide, by decide, by decide⟩, rfl, by decide, by decide, by decide +kernel,
    by decide +kernel, by decide +kernel⟩))

/-- A division of the head: the strict piece, from its facts' dividend and divisor. -/
theorem qk_div {pc d a r : Nat} {x y : BitVec 64} {F : List (Nat × Value)}
    (hc : kernel.code[pc]? =
      some ⟨none, .int ⟨.div, .int .u 32, false, [some d], [.reg a, .reg r]⟩⟩)
    (ha : (a, Value.bits 32 x) ∈ F) (hr : (r, Value.bits 32 y) ∈ F)
    (hnz : (ixQt pc).lookup r = some (VTag.nonzero 32)) (hd : ∀ q ∈ F, q.1 ≠ d)
    (hpc : pc ∉ paramAdds ∧ pc ∉ prefetchTensorMapSites ∧ pc ∉ Assumptions.sharedBitsSites)
    (hpk : Assumptions.peerPack pc = none)
    (hB : d ∉ (ixQt (pc + 1)).map Prod.fst)
    (hq : checkTagSubset (ixQt (pc + 1)) (ixQt pc) = true) :
    TagPath kernel Assumptions.all L g (QT ixQt) pc F (pc + 1)
      ((d, .bits 32 (divu32 x y)) :: F) := by
  intro t ht hQ
  have hTyped : EnvTyped (ixQt pc) t := by simpa [QT, ht.1] using hQ
  have hx := holds_mem ht.2.2.2.2 ha
  have hy := holds_mem ht.2.2.2.2 hr
  obtain ⟨_, hword, z, rfl, hnz'⟩ := hTyped r (.nonzero 32) hnz
  rw [hy] at hword
  obtain ⟨-, rfl⟩ := Value.bits.inj (Option.some.inj hword)
  have hiu : ∀ z : BitVec 64, intOf IType.u 32 z = ((z.toNat : Int) % 4294967296) := by
    intro z
    simp only [intOf]
    split <;> first | omega | simp_all
  have hz : ((truncBits 32 y).toNat : Int) % 4294967296 ≠ 0 := by
    rwa [hiu] at hnz'
  have hnn : ∀ z : Nat, ¬ ((z : Int) % 4294967296 < 0) := fun z => by omega
  let i : IntInstr := ⟨.div, .int .u 32, false, [some d], [.reg a, .reg r]⟩
  let path : List (Nat × Instr) := [(pc, ⟨none, .int i⟩)]
  let u := PTX.next (setReg t d (.bits 32 (divu32 x y)))
  have hcert : V5.Cert.checkCodeTable kernel path := by
    simp [V5.Cert.checkCodeTable, path, i, hc]
  have hLocal := div_hL (L := L) (g := g) (i := i) hpc.1 hpc.2.1 hpc.2.2
    (fun s hs => Assumptions.peerPackRule_of_none (by rw [hs]; exact hpk)) t ht.1
  have he : execLocalA Assumptions.all L g t (.int i) = .ok u := by
    rw [V5.Core.NoSegments.exec noSegments, execLocalRule_of_none hLocal,
      execLocal_int (i := i) rfl]
    simp [i, u, execInt, intResult, intDiv, readBits, readReg, hx, hy, hiu, hz, hnn,
      bind, Except.bind, pure, Except.pure, DType.intLanes?, DType.width, divu32]
  have hrun : V5.Core.run kernel Assumptions.all L g 1 t = some u :=
    V5.Cert.runPath_generic hcert (V5.Cert.execPath_step ht.1
      (V5.Cert.execInstr_unguarded ht.2.2.2.1 rfl he) rfl)
  have hAt : At u (pc + 1) ((d, .bits 32 (divu32 x y)) :: F) := ht.set hd
  refine ⟨u, V5.Core.run_rtg hrun, hAt, ?_⟩
  intro j tg hj
  rw [hAt.1] at hj
  have hjd : j ≠ d := by
    intro h
    apply hB
    subst h
    exact List.mem_map_of_mem (f := Prod.fst) (lookup_mem hj)
  change ∃ v, Function.update t.regs d _ j = some v ∧ tg.sat v
  rw [Function.update_of_ne hjd]
  exact typedSubset hq hTyped j tg hj

/-- A `selp` of a stored word: the strict piece (it touches no tagged register). -/
theorem qk_selp (hP : Plain L g) {pc d a p : Nat} {x : BitVec 64} {b : Int} {c : Bool}
    {F : List (Nat × Value)}
    (hc : kernel.code[pc]? =
      some ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [.reg a, .imm b, .reg p]⟩⟩)
    (ha : (a, Value.bits 32 x) ∈ F) (hp : (p, Value.pred c) ∈ F) (hd : ∀ q ∈ F, q.1 ≠ d)
    (hs : QSide pc) :
    TagPath kernel Assumptions.all L g (QT ixQt) pc F (pc + 1)
      ((d, .bits 32 (sel c x (i32 b))) :: F) := by
  obtain ⟨hpc, hpk, hl1, hl2, hB, hq, hlen⟩ := hs
  exact typedFrameSegment rulesFrame (selpRiSeg hc ha hp hd
    (div_hL hpc.1 hpc.2.1 hpc.2.2
      (fun t ht => Assumptions.peerPackRule_of_none (by rw [ht]; exact hpk))))
    (by omega) hlen (Nat.le_succ pc) (restrictPlainSegs hP.segs hl2 hl1) hB hq

/-- A `selp` of two immediates on a predicate fact: the strict piece (it writes a register the
tags do not name). -/
theorem qk_selpIi (hP : Plain L g) {pc d p : Nat} {a b : Int} {c : Bool} {F : List (Nat × Value)}
    (hc : kernel.code[pc]? =
      some ⟨none, .int ⟨.selp, .int .b 32, false, [some d], [.imm a, .imm b, .reg p]⟩⟩)
    (hp : (p, Value.pred c) ∈ F) (hd : ∀ q ∈ F, q.1 ≠ d)
    (hs : QSide pc) :
    TagPath kernel Assumptions.all L g (QT ixQt) pc F (pc + 1)
      ((d, w32 (sel c (i32 a) (i32 b))) :: F) := by
  obtain ⟨hpc, hpk, hl1, hl2, hB, hq, hlen⟩ := hs
  exact typedFrameSegment rulesFrame (selpFirstSeg hc rfl (x := i32 a) (fun _ _ => rfl) hp hd
    (div_hL hpc.1 hpc.2.1 hpc.2.2
      (fun t ht => Assumptions.peerPackRule_of_none (by rw [ht]; exact hpk))))
    (by omega) hlen (Nat.le_succ pc) (restrictPlainSegs hP.segs hl2 hl1) hB hq

/-- **The main loop's block head** (pcs 2432–2445), strictly. -/
theorem qk_head (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2432 (factsFrom (ixLive 2432) (ixVal P L g c)) 2446
      (factsFrom (ixLive 2446) (ixVal P L g c)) := by
  refine TagPath.comp (b := 2433) (G := (589, w32 (divu32 c.m0 (pw P.page))) ::
    factsFrom (ixLive 2432) (ixVal P L g c))
    (qk_div (a := 2974) (r := 497) (mla_code% 2432) (mem_factsFrom_eq (by decide +kernel) rfl)
      (mem_factsFrom_eq (by decide +kernel) rfl) (by decide +kernel)
      (not_mem_factsFrom (by decide +kernel)) ⟨by decide, by decide, by decide⟩ rfl
      (by decide +kernel) (by decide +kernel)) ?_
  refine TagPath.comp (b := 2435) (G := factsFrom (ixLive 2435) (ixVal P L g c)) (by ixq_seg) ?_
  refine TagPath.comp (b := 2436) (G := (592, w32 (divu32 c.m1 (pw P.page))) ::
    factsFrom (ixLive 2435) (ixVal P L g c))
    (qk_div (a := 2973) (r := 497) (mla_code% 2435) (mem_factsFrom_eq (by decide +kernel) rfl)
      (mem_factsFrom_eq (by decide +kernel) rfl) (by decide +kernel)
      (not_mem_factsFrom (by decide +kernel)) ⟨by decide, by decide, by decide⟩ rfl
      (by decide +kernel) (by decide +kernel)) ?_
  ixq_seg

/-- **The extra loop's block head** (pcs 2520–2533), strictly. -/
theorem qk_xhead (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2520 (factsFrom (ixLive 2520) (ixVal P L g c)) 2534
      (factsFrom (ixLive 2534) (ixVal P L g c)) := by
  refine TagPath.comp (b := 2521) (G := (627, w32 (divu32 c.e0 (pw P.extraPage))) ::
    factsFrom (ixLive 2520) (ixVal P L g c))
    (qk_div (a := 2982) (r := 502) (mla_code% 2520) (mem_factsFrom_eq (by decide +kernel) rfl)
      (mem_factsFrom_eq (by decide +kernel) rfl) (by decide +kernel)
      (not_mem_factsFrom (by decide +kernel)) ⟨by decide, by decide, by decide⟩ rfl
      (by decide +kernel) (by decide +kernel)) ?_
  refine TagPath.comp (b := 2523) (G := factsFrom (ixLive 2523) (ixVal P L g c)) (by ixq_seg) ?_
  refine TagPath.comp (b := 2524) (G := (630, w32 (divu32 c.e1 (pw P.extraPage))) ::
    factsFrom (ixLive 2523) (ixVal P L g c))
    (qk_div (a := 2981) (r := 502) (mla_code% 2523) (mem_factsFrom_eq (by decide +kernel) rfl)
      (mem_factsFrom_eq (by decide +kernel) rfl) (by decide +kernel)
      (not_mem_factsFrom (by decide +kernel)) ⟨by decide, by decide, by decide⟩ rfl
      (by decide +kernel) (by decide +kernel)) ?_
  ixq_seg

/-- **The main loop's stored coordinates and validity bits** (pcs 2449–2463), strictly. -/
theorem qk_val (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2449 (ixFacts P L g c .wA) 2464
      (ixFacts P L g c .sA1) := by
  refine TagPath.comp (b := 2452) (G := (Regs.ixMain0Valid, .pred (okM0 c)) ::
    factsFrom (ixLive 2452) (ixVal P L g c)) (by ixq_seg) ?_
  refine TagPath.comp (b := 2453) (G := (598, w32 (sel (okM0 c) (i32 1) (i32 0))) ::
    (Regs.ixMain0Valid, .pred (okM0 c)) :: factsFrom (ixLive 2452) (ixVal P L g c))
    (qk_selpIi hP (mla_code% 2452) (by simp) (by ix_hd) (by qk_side)) ?_
  refine TagPath.comp (b := 2454) (G := (599, w32 (mad32 (divu32 c.m0 (pw P.page))
    (ixDiv528 (pw P.blockStride))
    (sub32 c.m0 (mul32 (divu32 c.m0 (pw P.page)) (pw P.page))))) ::
    (Regs.ixMain0Valid, .pred (okM0 c)) :: factsFrom (ixLive 2454) (ixVal P L g c)) (by ixq_seg) ?_
  refine TagPath.comp (b := 2455) (G := (600, w32 (ixCoord c.m0 (pw P.page)
    (ixDiv528 (pw P.blockStride)) (okM0 c))) ::
    (599, w32 (mad32 (divu32 c.m0 (pw P.page)) (ixDiv528 (pw P.blockStride))
    (sub32 c.m0 (mul32 (divu32 c.m0 (pw P.page)) (pw P.page))))) ::
    (Regs.ixMain0Valid, .pred (okM0 c)) :: factsFrom (ixLive 2454) (ixVal P L g c))
    (qk_selp hP (b := -1) (mla_code% 2454) (by simp) (by simp) (by ix_hd) (by qk_side)) ?_
  refine TagPath.comp (b := 2458) (G := (Regs.ixMain1Valid, .pred (okM1 c)) ::
    factsFrom (ixLive 2458) (ixVal P L g c)) (by ixq_seg) ?_
  refine TagPath.comp (b := 2459) (G := (601, w32 (sel (okM1 c) (i32 2) (i32 0))) ::
    (Regs.ixMain1Valid, .pred (okM1 c)) :: factsFrom (ixLive 2458) (ixVal P L g c))
    (qk_selpIi hP (mla_code% 2458) (by simp) (by ix_hd) (by qk_side)) ?_
  refine TagPath.comp (b := 2461) (G := (603, w32 (mad32 (divu32 c.m1 (pw P.page))
    (ixDiv528 (pw P.blockStride))
    (sub32 c.m1 (mul32 (divu32 c.m1 (pw P.page)) (pw P.page))))) ::
    (Regs.ixMain1Valid, .pred (okM1 c)) :: factsFrom (ixLive 2461) (ixVal P L g c)) (by ixq_seg) ?_
  refine TagPath.comp (b := 2462) (G := (604, w32 (ixCoord c.m1 (pw P.page)
    (ixDiv528 (pw P.blockStride)) (okM1 c))) ::
    (603, w32 (mad32 (divu32 c.m1 (pw P.page)) (ixDiv528 (pw P.blockStride))
    (sub32 c.m1 (mul32 (divu32 c.m1 (pw P.page)) (pw P.page))))) ::
    (Regs.ixMain1Valid, .pred (okM1 c)) :: factsFrom (ixLive 2461) (ixVal P L g c))
    (qk_selp hP (b := -1) (mla_code% 2461) (by simp) (by simp) (by ix_hd) (by qk_side)) ?_
  ixq_seg

/-- **The extra loop's stored coordinates and validity bits** (pcs 2537–2552), strictly. -/
theorem qk_xval (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2537 (ixFacts P L g c .wB) 2553
      (ixFacts P L g c .sB1) := by
  refine TagPath.comp (b := 2540) (G := (Regs.ixExtra0Valid, .pred (okE0 c)) ::
    factsFrom (ixLive 2540) (ixVal P L g c)) (by ixq_seg) ?_
  refine TagPath.comp (b := 2541) (G := (636, w32 (sel (okE0 c) (i32 1) (i32 0))) ::
    (Regs.ixExtra0Valid, .pred (okE0 c)) :: factsFrom (ixLive 2540) (ixVal P L g c))
    (qk_selpIi hP (mla_code% 2540) (by simp) (by ix_hd) (by qk_side)) ?_
  refine TagPath.comp (b := 2542) (G := (637, w32 (mad32 (divu32 c.e0 (pw P.extraPage))
    (ixDiv528 (pw P.extraBlockStride))
    (sub32 c.e0 (mul32 (divu32 c.e0 (pw P.extraPage)) (pw P.extraPage))))) ::
    (Regs.ixExtra0Valid, .pred (okE0 c)) :: factsFrom (ixLive 2542) (ixVal P L g c)) (by ixq_seg) ?_
  refine TagPath.comp (b := 2543) (G := (638, w32 (ixCoord c.e0 (pw P.extraPage)
    (ixDiv528 (pw P.extraBlockStride)) (okE0 c))) ::
    (637, w32 (mad32 (divu32 c.e0 (pw P.extraPage)) (ixDiv528 (pw P.extraBlockStride))
    (sub32 c.e0 (mul32 (divu32 c.e0 (pw P.extraPage)) (pw P.extraPage))))) ::
    (Regs.ixExtra0Valid, .pred (okE0 c)) :: factsFrom (ixLive 2542) (ixVal P L g c))
    (qk_selp hP (b := -1) (mla_code% 2542) (by simp) (by simp) (by ix_hd) (by qk_side)) ?_
  refine TagPath.comp (b := 2547) (G := (Regs.ixExtra1Valid, .pred (okE1 c)) ::
    factsFrom (ixLive 2547) (ixVal P L g c)) (by ixq_seg) ?_
  refine TagPath.comp (b := 2548) (G := (640, w32 (sel (okE1 c) (i32 2) (i32 0))) ::
    (Regs.ixExtra1Valid, .pred (okE1 c)) :: factsFrom (ixLive 2547) (ixVal P L g c))
    (qk_selpIi hP (mla_code% 2547) (by simp) (by ix_hd) (by qk_side)) ?_
  refine TagPath.comp (b := 2550) (G := (642, w32 (mad32 (divu32 c.e1 (pw P.extraPage))
    (ixDiv528 (pw P.extraBlockStride))
    (sub32 c.e1 (mul32 (divu32 c.e1 (pw P.extraPage)) (pw P.extraPage))))) ::
    (Regs.ixExtra1Valid, .pred (okE1 c)) :: factsFrom (ixLive 2550) (ixVal P L g c)) (by ixq_seg) ?_
  refine TagPath.comp (b := 2551) (G := (643, w32 (ixCoord c.e1 (pw P.extraPage)
    (ixDiv528 (pw P.extraBlockStride)) (okE1 c))) ::
    (642, w32 (mad32 (divu32 c.e1 (pw P.extraPage)) (ixDiv528 (pw P.extraBlockStride))
    (sub32 c.e1 (mul32 (divu32 c.e1 (pw P.extraPage)) (pw P.extraPage))))) ::
    (Regs.ixExtra1Valid, .pred (okE1 c)) :: factsFrom (ixLive 2550) (ixVal P L g c))
    (qk_selp hP (b := -1) (mla_code% 2550) (by simp) (by simp) (by ix_hd) (by qk_side)) ?_
  ixq_seg

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's reference invariant

The counts of the role's ledger (`Cnt.lean`) at each state, before any undefined behaviour: the
state is in block `i` of the ring (the main cache's blocks, then the extra cache's, one ring):
the slot is `i % 4`, the parity bit `i / 4 % 2`, and each slot `s` was polled (`coordFree s`)
and arrived on (`coordReady s`) once per earlier block that used it (`ringUses 4 s i`), the poll
of block `i` counted from its success on (`incW`). Before the loops (`preSite`: the length
loads and the first index pair) the block is `0`.

The loops' counters against the block (`Ctr`, over the state's own length words `l0`, `l1`, with
the main cache's blocks `M = nMain l0`, the total `R = roundsOf l0 l1` and the main loop's
`min M R`, `RefArith.lean`): a main block `i` is below `min M R`, with the counter `i + 1` and
the negative counter `i - min M R` (`MainW`); the extra cache's first pair is at block `M < R`;
an extra block `i` is between `M` and `R`, with the counter `i + 1` and the negative counter
`i - R` (`XW`); the barrier and the exit are at block `R`.

The writes (`StEq`, `StCount.lean`): the class `st` counts `(2 + [lane % 4 = 0]) i` writes for the
`i` finished blocks and the state's own.

The transitions' ring words (`Keeps`): the loops' heads, the main loop's exit and the extra
loop's entry keep the slot and parity and lead to a site before a poll; the blocks' ends advance
the slot and the parity (`ixParNext`); the set-up's transitions keep the zero ring. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- The poll of the current block has succeeded (the sites after it, up to the arrival). -/
@[expose]
def incW : IxSite → Nat
  | .sA1 | .sA2 | .stA | .bA | .arrA | .sB1 | .sB2 | .stB | .bB | .arrB => 1
  | _ => 0

/-- A site that has made no store of its block. -/
theorem stDone_incW {s : IxSite} (h : incW s = 0) (el : Nat) : stDone L g s el = 0 := by
  cases s <;> first | rfl | exact absurd h (by decide)

/-- The sites before the loops. -/
@[expose]
def preSite : IxSite → Bool
  | .lenA | .lenB | .pre => true
  | _ => false

/-- Block `i` of the main loop: below the main loop's count, the counter `i + 1`, the negative
counter `i - min M R`, the extra loop's counter at the main cache's blocks and the next pair's
address `256 (i + 1)` bytes above the lane's first pair's (`ixApB`). -/
@[expose]
def MainW (P : Params) (L : Launch) (g : Nat) (c : IxCtl) (i : Nat) : Prop :=
  i < nMin c.l0 c.l1 ∧ c.cnt = W (i + 1) ∧
    c.neg = W ((2 ^ 32 - nMin c.l0 c.l1 + i) % 2 ^ 32) ∧ c.xb = W (nMain c.l0) ∧
    c.aptr = ixApB P L g + W (256 * (i + 1))

/-- Block `i` of the extra loop: between the main cache's blocks and the total, the counter
`i + 1`, the negative counter `i - R` and the next pair's position word `64 (i - M)` above its
first value (`ixXa0`). -/
@[expose]
def XW (L : Launch) (g : Nat) (c : IxCtl) (i : Nat) : Prop :=
  nMain c.l0 < roundsOf c.l0 c.l1 ∧ nMain c.l0 ≤ i ∧ i < roundsOf c.l0 c.l1 ∧
    c.xb = W (i + 1) ∧ c.xn = W ((2 ^ 32 - roundsOf c.l0 c.l1 + i) % 2 ^ 32) ∧
    c.xa = W (((ixXa0 L g).toNat + 64 * (i - nMain c.l0)) % 2 ^ 32)

/-- **The loops' counters at site `s` in block `i`**; a pair load of the next block (`pf`,
`xpf`) is made only below the loop's count. -/
@[expose]
def Ctr (P : Params) (L : Launch) (g : Nat) : IxSite → IxCtl → Nat → Prop
  | .lenA, _, _ | .lenB, _, _ => True
  | .pre, c, _ => c.xb = W (nMain c.l0)
  | .xpre, c, i => nMain c.l0 < roundsOf c.l0 c.l1 ∧ i = nMain c.l0 ∧ c.xb = W (nMain c.l0)
  | .bar, c, i | .exit, c, i => i = roundsOf c.l0 c.l1
  | .pf, c, i => MainW P L g c i ∧ i + 1 < nMin c.l0 c.l1
  | .wA, c, i | .sA1, c, i | .sA2, c, i | .stA, c, i | .bA, c, i | .arrA, c, i =>
    MainW P L g c i
  | .xpf, c, i => XW L g c i ∧ i + 1 < roundsOf c.l0 c.l1
  | .wB, c, i | .sB1, c, i | .sB2, c, i | .stB, c, i | .bB, c, i | .arrB, c, i =>
    XW L g c i

/-- The ring's counts at block `i` (`w`: the current poll's success). -/
@[expose]
def RingCounts (L : Launch) (g : Nat) (n : Cnt → Nat) (i w : Nat) : Prop :=
  ∀ s : Fin 4, n (.acq (MbarRow.loc L g (.coordFree s))) = ringUses 4 s.val (i + w) ∧
    n (.arrive (MbarRow.loc L g (.coordReady s))) = ringUses 4 s.val i

/-- The invariant's body: block `i`, its ring words, the counts and the loops' counters. -/
@[expose]
def Body (P : Params) (L : Launch) (g : Nat) (d : D) (n : Cnt → Nat) : Prop :=
  ∃ i, (preSite d.site = true → i = 0) ∧ d.c.slot = MbarRow.slot4 i ∧
    d.c.par = decide (i / 4 % 2 = 1) ∧ RingCounts L g n i (incW d.site) ∧ Ctr P L g d.site d.c i ∧
    StEq L g d n i

/-- **The reference invariant** of a state with counts `n`, before undefined behaviour. -/
@[expose]
def Ref (P : Params) (L : Launch) (g : Nat) (d : D) (n : Cnt → Nat) : Prop :=
  n .ub = 0 → Body P L g d n

/-! ### The ring's arithmetic -/

/-- The four slots' uses before block `i` are `i`. -/
theorem ring_sum (i : Nat) :
    ringUses 4 0 i + ringUses 4 1 i + ringUses 4 2 i + ringUses 4 3 i = i := by
  simp only [ringUses]; omega

/-- The uses of block `i`'s slot before it are `i / 4`. -/
theorem ring_here (i : Nat) : ringUses 4 (MbarRow.slot4 i).val i = i / 4 :=
  ringUses_here rfl (Nat.mod_lt _ (by decide))

/-- Block `i` uses slot `i % 4` once more. -/
theorem ring_succ (s : Fin 4) (i : Nat) :
    ringUses 4 s.val (i + 1) = ringUses 4 s.val i + if MbarRow.slot4 i = s then 1 else 0 := by
  rw [ringUses_succ s.isLt]
  simp only [MbarRow.slot4, Fin.ext_iff]

/-- The slot after block `i`'s. -/
theorem slot_succ (i : Nat) : MbarRow.slot4 i + 1 = MbarRow.slot4 (i + 1) := by
  simp only [MbarRow.slot4, Fin.ext_iff, Fin.val_add]; omega

/-- The parity after block `i`'s. -/
theorem par_succ (i : Nat) :
    ixParNext (decide (i / 4 % 2 = 1)) (MbarRow.slot4 i) = decide ((i + 1) / 4 % 2 = 1) := by
  simp only [ixParNext, MbarRow.slot4, Fin.ext_iff]
  by_cases h : i % 4 = 3
  · have : (i + 1) / 4 = i / 4 + 1 := by omega
    simp only [h, this]
    rcases Nat.mod_two_eq_zero_or_one (i / 4) with h2 | h2 <;> simp [h2] <;> omega
  · have : (i + 1) / 4 = i / 4 := by omega
    simp [h, this]

/-! ### The transitions' ring words -/

/-- A transition result keeps the words' ring `c` and leads to a site before a poll. -/
@[expose]
def Keeps (c : IxCtl) (p : IxSite × IxCtl) : Prop :=
  p.2.slot = c.slot ∧ p.2.par = c.par ∧ incW p.1 = 0 ∧ preSite p.1 = false

theorem keeps_mainTop (c : IxCtl) : Keeps c (mainTop c) := by
  unfold mainTop; dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_mainDone (c : IxCtl) : Keeps c (ixMainDone c) := by
  unfold ixMainDone; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_xTop (c : IxCtl) : Keeps c (xTop c) := by
  unfold xTop; dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem keeps_afterXpre (c : IxCtl) : Keeps c (afterXpre L g c) := by
  unfold afterXpre; split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact keeps_xTop _

/-- A block's end: the next slot and parity. -/
theorem keeps_mainEnd (c : IxCtl) :
    Keeps { c with par := ixParNext c.par c.slot, slot := c.slot + 1 } (mainEnd c) := by
  unfold mainEnd; dsimp only; split
  · exact keeps_mainTop _
  · exact keeps_mainDone _

theorem keeps_xEnd (c : IxCtl) :
    Keeps { c with par := ixParNext c.par c.slot, slot := c.slot + 1 } (xEnd c) := by
  unfold xEnd; dsimp only; split
  · exact keeps_xTop _
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- A set-up result: the zero ring, before a poll. -/
@[expose]
def Zero (p : IxSite × IxCtl) : Prop := p.2.slot = 0 ∧ p.2.par = false ∧ incW p.1 = 0

theorem zero_noMain (c : IxCtl) : Zero (ixNoMain c) := by
  unfold ixNoMain
  obtain ⟨h1, h2, h3, -⟩ := keeps_mainDone { c with slot := 0, par := false }
  exact ⟨h1, h2, h3⟩

theorem zero_afterPre (c : IxCtl) : Zero (afterPre P L g c) := by
  unfold afterPre; split
  · exact zero_noMain _
  · unfold mainEntry
    obtain ⟨h1, h2, h3, -⟩ := keeps_mainTop
      _
    exact ⟨h1, h2, h3⟩

theorem zero_lens {c : IxCtl} (h1 : c.slot = 0) (h2 : c.par = false) : Zero (ixLens c) := by
  unfold ixLens; dsimp only; split
  · exact zero_noMain _
  · exact ⟨h1, h2, rfl⟩

theorem zero_afterA (P : Params) {c : IxCtl} (h1 : c.slot = 0) (h2 : c.par = false) :
    Zero (ixAfterA P c) := by
  unfold ixAfterA; split
  · exact zero_lens h1 h2
  · exact ⟨h1, h2, rfl⟩

theorem zero_first (P : Params) (L : Launch) (g : Nat) : Zero (ixFirst P L g) := by
  unfold ixFirst; dsimp only; split
  · exact ⟨rfl, rfl, rfl⟩
  · split
    · exact zero_afterA P rfl rfl
    · exact ⟨rfl, rfl, rfl⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's loop counters along the transitions

Each transition of the control machine (`Machine.lean`, `Lib/IndexVal.lean`) leads to a site
whose counters (`Ctr`, `Ref.lean`) hold in the block the reference invariant assigns: the set-up
(`ctr_first`, `ctr_afterA`, `ctr_lens`, `ctr_afterPre`) in block 0, a main block's end
(`ctr_mainEnd`) and an extra block's end (`ctr_xEnd`) in the next block, the extra cache's first
pair (`ctr_afterXpre`) in block `M`. A skipped main loop has no block at all (`ctr_noMain`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

/-- The main loop's head in block `i`. -/
theorem ctr_mainTop {c : IxCtl} {i : Nat} (hi : i < nMin c.l0 c.l1) (hc : c.cnt = W i)
    (hn : c.neg = W ((2 ^ 32 - nMin c.l0 c.l1 + i) % 2 ^ 32)) (hx : c.xb = W (nMain c.l0))
    (ha : c.aptr = ixApB P L g + W (256 * (i + 1))) :
    Ctr P L g (mainTop c).1 (mainTop c).2 i := by
  have hm := (nMain_bnd c.l0).2.1
  have hmin : nMin c.l0 c.l1 ≤ nMain c.l0 := Nat.min_le_left _ _
  have hw : addi c.cnt 1 = W (i + 1) := by rw [hc]; exact addi1_W (by omega)
  unfold mainTop; dsimp only
  split
  · exact (⟨hi, hw, hn, hx, ha⟩ : MainW P L g { c with cnt := addi c.cnt 1 } i)
  · rename_i h
    have hge : scmp .ge .s (W (i + 1)) (ixNmin c.l0 c.l1) = decide (nMin c.l0 c.l1 ≤ i + 1) := by
      obtain ⟨-, hm2, -⟩ := nMain_bnd c.l0
      have := rounds_lt c.l0 c.l1
      rw [(nmin_pos (by simp only [nMin] at hi; omega)).2]
      exact scmp_ge_W (by omega) (by omega)
    rw [hw, hge] at h
    simp only [decide_eq_true_eq] at h
    exact ⟨⟨hi, hw, hn, hx, ha⟩, by dsimp only at h ⊢; omega⟩

/-- After the main loop, in block `min M R`. -/
theorem ctr_mainDone {c : IxCtl} {i : Nat} (hR : 0 < roundsOf c.l0 c.l1)
    (hi : i = nMin c.l0 c.l1) (hx : c.xb = W (nMain c.l0)) :
    Ctr P L g (ixMainDone c).1 (ixMainDone c).2 i := by
  obtain ⟨-, hr2, -⟩ := nblk_pos (tot_of_pos hR)
  obtain ⟨-, hm2, -⟩ := nMain_bnd c.l0
  have ht : scmp .ge .s c.xb (ixNblk c.l0 c.l1) = decide (roundsOf c.l0 c.l1 ≤ nMain c.l0) := by
    rw [hx, (nmin_pos hR).1]; exact scmp_ge_W (by omega) (by omega)
  have hmin : nMin c.l0 c.l1 = min (nMain c.l0) (roundsOf c.l0 c.l1) := rfl
  unfold ixMainDone
  rw [ht]
  split
  · rename_i h
    show i = roundsOf c.l0 c.l1
    simp only [decide_eq_true_eq] at h
    omega
  · rename_i h
    simp only [decide_eq_true_eq] at h
    show nMain c.l0 < roundsOf c.l0 c.l1 ∧ i = nMain c.l0 ∧ c.xb = W (nMain c.l0)
    exact ⟨by omega, by omega, hx⟩

/-- **A skipped main loop**: no block, the barrier. -/
theorem ctr_noMain {c : IxCtl} (hx : c.xb = W (nMain c.l0))
    (h : scmpi .lt .s (ixNmin c.l0 c.l1) 1 = true) : Ctr P L g (ixNoMain c).1 (ixNoMain c).2 0 := by
  obtain ⟨h0, hge⟩ := r_zero h
  unfold ixNoMain ixMainDone
  dsimp only
  rw [hx, hge]
  exact h0.symm

/-- The main loop's entry in block 0. -/
theorem ctr_afterPre {c : IxCtl} (hx : c.xb = W (nMain c.l0)) :
    Ctr P L g (afterPre P L g c).1 (afterPre P L g c).2 0 := by
  unfold afterPre
  split
  · exact ctr_noMain hx ‹_›
  · rename_i h
    have hR : 0 < roundsOf c.l0 c.l1 := by
      cases ht : scmpi .lt .s (totL c.l0 c.l1) 64
      · exact (nblk_pos ht).1
      · exact absurd (nblk_zero ht).2.1 h
    obtain ⟨-, hm2, -⟩ := nMain_bnd c.l0
    have hmin : nMin c.l0 c.l1 = min (nMain c.l0) (roundsOf c.l0 c.l1) := rfl
    have h1 : 1 ≤ nMin c.l0 c.l1 := by have := (nMain_bnd c.l0).1; omega
    unfold mainEntry
    refine ctr_mainTop (by simp only; omega) rfl ?_ hx (addi64_eq _ (by decide))
    simp only [(nmin_pos hR).2]
    rw [neg32_W (by omega), Nat.add_zero]

/-- After the lengths, in block 0. -/
theorem ctr_lens (c : IxCtl) : Ctr P L g (ixLens c).1 (ixLens c).2 0 := by
  unfold ixLens; dsimp only
  split
  · exact ctr_noMain (eq_W _) ‹_›
  · exact (eq_W _ : ixNmain c.l0 = W (nMain c.l0))

theorem ctr_afterA (P : Params) (c : IxCtl) : Ctr P L g (ixAfterA P c).1 (ixAfterA P c).2 0 := by
  unfold ixAfterA
  split
  · exact ctr_lens c
  · trivial

/-- **The first state's counters**, in block 0. -/
theorem ctr_first {P : Params} {L : Launch} {m : Mem0} (hp : Pre P L m) (g : Nat) :
    Ctr P L g (ixFirst P L g).1 (ixFirst P L g).2 0 := by
  unfold ixFirst
  simp only [batch_in hp g, Bool.false_eq_true, ite_false]
  split
  · exact ctr_afterA P _
  · trivial

/-- **The end of main block `i`**: block `i + 1`. -/
theorem ctr_mainEnd {c : IxCtl} {i : Nat} (h : MainW P L g c i) :
    Ctr P L g (mainEnd c).1 (mainEnd c).2 (i + 1) := by
  obtain ⟨hi, hc, hn, hx, ha⟩ := h
  obtain ⟨-, hm2, -⟩ := nMain_bnd c.l0
  have ha1 : addi64 c.aptr 256 = ixApB P L g + W (256 * (i + 1 + 1)) := by
    rw [ha, addi64_eq _ (by decide), BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2
  have hmin : nMin c.l0 c.l1 = min (nMain c.l0) (roundsOf c.l0 c.l1) := rfl
  have hR : 0 < roundsOf c.l0 c.l1 := by simp only [nMin] at hi; omega
  have hn1 : addi c.neg 1 = W ((2 ^ 32 - nMin c.l0 c.l1 + (i + 1)) % 2 ^ 32) := by
    rw [hn, addi_Wm (by omega) (by omega)]
    congr 1
    simp only [Int.toNat_one]
    omega
  have ht : scmpi .ne .b (addi c.neg 1) 0 = decide (i + 1 ≠ nMin c.l0 c.l1) := by
    rw [hn1, scmpi_ne_b_W (by omega) (by omega) (by omega)]
    simp only [Int.toNat_zero, decide_eq_decide]
    simp only [nMin] at hi ⊢
    omega
  unfold mainEnd; dsimp only
  rw [ht]
  split
  · rename_i h
    simp only [decide_eq_true_eq] at h
    exact ctr_mainTop (by simp only; omega) hc hn1 hx ha1
  · rename_i h
    simp only [decide_eq_true_eq, not_not] at h
    exact ctr_mainDone hR h hx

/-- The extra loop's head in block `i`. -/
theorem ctr_xTop {c : IxCtl} {i : Nat} (hMR : nMain c.l0 < roundsOf c.l0 c.l1)
    (h1 : nMain c.l0 ≤ i) (h2 : i < roundsOf c.l0 c.l1) (hxb : c.xb = W i)
    (hxn : c.xn = W ((2 ^ 32 - roundsOf c.l0 c.l1 + i) % 2 ^ 32))
    (hxa : c.xa = W (((ixXa0 L g).toNat + 64 * (i - nMain c.l0)) % 2 ^ 32)) :
    Ctr P L g (xTop c).1 (xTop c).2 i := by
  have hr2 := (nblk_pos (tot_of_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hMR))).2.1
  have hw : addi c.xb 1 = W (i + 1) := by rw [hxb]; exact addi1_W (by omega)
  unfold xTop; dsimp only
  split
  · exact (⟨hMR, h1, h2, hw, hxn, hxa⟩ : XW L g { c with xb := addi c.xb 1 } i)
  · rename_i h
    have hge : scmp .ge .s (W (i + 1)) (ixNblk c.l0 c.l1) =
        decide (roundsOf c.l0 c.l1 ≤ i + 1) := by
      rw [(nmin_pos (by omega)).1]
      exact scmp_ge_W (by omega) (by omega)
    rw [hw, hge] at h
    simp only [decide_eq_true_eq] at h
    exact ⟨⟨hMR, h1, h2, hw, hxn, hxa⟩, by dsimp only at h ⊢; omega⟩

/-- **The extra cache's first pair**: block `M`. -/
theorem ctr_afterXpre {c : IxCtl} {i : Nat} (h : Ctr P L g .xpre c i) :
    Ctr P L g (afterXpre L g c).1 (afterXpre L g c).2 i := by
  obtain ⟨hMR, rfl, hx⟩ := h
  have hR : 0 < roundsOf c.l0 c.l1 := by omega
  obtain ⟨-, hr2, -⟩ := nblk_pos (tot_of_pos hR)
  obtain ⟨-, hm2, -⟩ := nMain_bnd c.l0
  have hnb := (nmin_pos hR).1
  have ht : scmp .ge .s c.xb (ixNblk c.l0 c.l1) = false := by
    rw [hx, hnb, scmp_ge_W (by omega) (by omega)]
    simp only [decide_eq_false_iff_not, not_le]
    exact hMR
  unfold afterXpre
  rw [ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ctr_xTop hMR (Nat.le_refl _) hMR hx ?_ ?_
  · simp only [hx, hnb, sub32_Wm]
    congr 1
    omega
  · have hlt : (ixXa0 L g).toNat < 2 ^ 32 := by
      simp only [ixXa0, or32, r32, truncBits, BitVec.toNat_or, BitVec.toNat_ofNat]
      exact Nat.or_lt_two_pow (by omega) (by omega)
    apply BitVec.eq_of_toNat_eq
    simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hlt, W,
      BitVec.toNat_ofNat]
    omega

/-- **The end of extra block `i`**: block `i + 1`, or the barrier at the total. -/
theorem ctr_xEnd {c : IxCtl} {i : Nat} (h : XW L g c i) :
    Ctr P L g (xEnd c).1 (xEnd c).2 (i + 1) := by
  obtain ⟨hMR, h1, h2, hxb, hxn, hxa⟩ := h
  have hr2 := (nblk_pos (tot_of_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hMR))).2.1
  have hn1 : addi c.xn 1 = W ((2 ^ 32 - roundsOf c.l0 c.l1 + (i + 1)) % 2 ^ 32) := by
    rw [hxn, addi_Wm (by omega) (by omega)]
    congr 1
    simp only [Int.toNat_one]
    omega
  have ht : scmpi .ne .b (addi c.xn 1) 0 = decide (i + 1 ≠ roundsOf c.l0 c.l1) := by
    rw [hn1, scmpi_ne_b_W (by omega) (by omega) (by omega)]
    simp only [Int.toNat_zero, decide_eq_decide]
    omega
  unfold xEnd; dsimp only
  rw [ht]
  split
  · rename_i h
    simp only [decide_eq_true_eq] at h
    refine ctr_xTop hMR (show nMain c.l0 ≤ i + 1 by omega)
      (show i + 1 < roundsOf c.l0 c.l1 by omega) hxb hn1 ?_
    rw [hxa, addi_Wm (by decide) (by decide)]
    dsimp only
    simp only [show (64 : Int).toNat = 64 from rfl]
    congr 1
    omega
  · rename_i h
    simp only [decide_eq_true_eq, not_not] at h
    exact h

/-- **A loop site is in a block below the total.** -/
theorem ctr_blk_lt {s : IxSite} {c : IxCtl} {i : Nat} (h : Ctr P L g s c i)
    (hs : s ≠ .lenA ∧ s ≠ .lenB ∧ s ≠ .pre ∧ s ≠ .xpre ∧ s ≠ .bar ∧ s ≠ .exit) :
    i < roundsOf c.l0 c.l1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  cases s <;> first
    | exact absurd rfl ‹_›
    | exact Nat.lt_of_lt_of_le h.1 (Nat.min_le_right _ _)
    | exact Nat.lt_of_lt_of_le h.1.1 (Nat.min_le_right _ _)
    | exact h.2.2.1
    | exact h.1.2.2.1

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The index warp's states fire no undefined behaviour

-- domain: consistent

One declaration per site family, from the register facts of the site (`AtD`), the tags of the data
registers (`QT ixQt`) and the alignment of the addresses the machine's counters give: the event
is no fault, and a store writes the bytes of a 32-bit value (the coordinates) or an 8-bit one (the
validity byte). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

section
variable {A : List Assumption} {L : Launch} {g : Nat} {t : TState}

/-- **A `.nc` pair load at an 8-aligned address reads its element.** -/
private theorem ncLoad2_eq {base : Nat} {ds : List Nat} {off : Int} {x : BitVec 64}
    (hds : ds.length = 2) (hr : t.regs base = some (.bits 64 x))
    (hal : (truncBits 64 x + BitVec.ofInt 64 off).toNat % 8 = 0)
    (hnc : A.any (·.ncLoads t.pc) = true) :
    ∃ a, loadTmpl A L g t .global true 32 ds base off = .readNC a (afterLoad t ds) := by
  unfold loadTmpl
  rw [ixGlobalAddress hr]
  simp only [bind, Except.bind, hds, Nat.reduceDiv]
  rw [V5.Core.elemAcc_ok (n := 4) (count := 2) (by norm_num) hal]
  simp [hnc]

/-- **A store of a pair of 32-bit values at an 8-aligned shared address writes the element's
bytes.** -/
theorem stPair_eq {base r0 r1 : Nat} {off : Int} {x : BitVec 64} {y0 y1 : BitVec 64}
    (hr : t.regs base = some (.bits 32 x)) (h0 : t.regs r0 = some (.bits 32 y0))
    (h1 : t.regs r1 = some (.bits 32 y1)) (hs : t.sub < 2)
    (hal : (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat % 8 = 0) :
    ∃ a, storeTmpl L g t .shared 32 base off [.reg r0, .reg r1] =
      .write a (Value.bits 32 (if t.sub = 0 then y0 else y1)).toBytes
        (afterStore t [.reg r0, .reg r1]) := by
  unfold storeTmpl
  rw [ixSharedAddress hr]
  simp only [bind, Except.bind, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceDiv]
  rw [V5.Core.elemAcc_ok (n := 4) (count := 2) (by norm_num) hal]
  have : t.sub = 0 ∨ t.sub = 1 := by omega
  rcases this with h | h <;>
    simp [h, readValue, readReg, h0, h1, storeValue, Value.bytes, pure, Except.pure]

/-- **A byte store of a 32-bit value at a shared address writes its low byte.** -/
theorem stByte_eq {base r : Nat} {off : Int} {x y : BitVec 64}
    (hr : t.regs base = some (.bits 32 x)) (hv : t.regs r = some (.bits 32 y))
    (hs : t.sub = 0) :
    ∃ a, storeTmpl L g t .shared 8 base off [.reg r] =
      .write a (Value.bits 8 (truncBits 8 y)).toBytes (afterStore t [.reg r]) := by
  unfold storeTmpl
  rw [ixSharedAddress hr]
  simp only [bind, Except.bind, List.length_singleton, Nat.reduceDiv]
  rw [V5.Core.elemAcc_ok (n := 1) (count := 1) (by norm_num) (Nat.mod_one _)]
  simp [hs, readValue, readReg, hv, storeValue, Value.bytes, Value.bitPattern, pure, Except.pure]

/-- **A butterfly shuffle of a 32-bit register fires a shuffle of its value.** -/
private theorem fires_shflBfly_ok {r d p : Nat} {b c : Int} {y : BitVec 64}
    (hr : t.regs r = some (.bits 32 y))
    (hblk : L.block % 32 = 0) {pc : Nat} {e : Event} {o : Option TState}
    (hf : Fires pc (eventTmpl A L g t (.warp ⟨.shfl .bfly, some (.int .b 32), [some d, some p],
      [.reg r, .imm b, .imm c], some (.imm (-1))⟩)) e o) :
    ∃ bv cv recv ok, e = ⟨pc, .shfl .bfly (.bits 32 y) bv cv recv ok⟩ := by
  simp only [eventTmpl] at hf
  have hw : warpTmpl L g t ⟨.shfl .bfly, some (.int .b 32), [some d, some p],
      [.reg r, .imm b, .imm c], some (.imm (-1))⟩ =
      shflTmpl L g t .bfly d (some p) (.reg r) (.imm b) (.imm c) (.imm (-1)) := by
    unfold warpTmpl
    have : WarpInstr.rule ⟨.shfl .bfly, some (.int .b 32), [some d, some p],
      [.reg r, .imm b, .imm c], some (.imm (-1))⟩ = some .threadShfl := rfl
    simp [this]
  rw [hw] at hf
  have hm : readBits L g t 32 (.imm (-1)) = .ok (BitVec.ofNat 64 (2 ^ 32 - 1)) := by
    rfl
  have ha : readValue L g t 32 (.reg r) = .ok (.bits 32 y) := by
    simp [readValue, readReg, hr, pure, Except.pure]
  have hb : readBits L g t 32 (.imm b) = .ok (truncBits 32 (BitVec.ofInt 64 b)) := by
    simp [readBits, pure, Except.pure]
  have hc : readBits L g t 32 (.imm c) = .ok (truncBits 32 (BitVec.ofInt 64 c)) := by
    simp [readBits, pure, Except.pure]
  have hfull : (BitVec.ofNat 64 (2 ^ 32 - 1)).toNat = 2 ^ 32 - 1 := rfl
  simp only [shflTmpl, hm, ha, hb, hc, hfull, hblk, Value.bytes, Nat.reduceDiv, and_self,
    ↓reduceIte, Fires] at hf
  obtain ⟨recv, ok, he, -⟩ := hf
  exact ⟨_, _, recv, ok, he⟩

end

/-- **What a store of the index warp writes**: the bytes of a 32-bit value (a coordinate) or of an
8-bit one (the validity byte). -/
@[expose]
def Bits (d : D) (e : Event) : Prop :=
  match d.site with
  | .stA | .stB => ∃ a z, e.kind = .wr a (Value.bits 32 z).toBytes
  | .bA | .bB => ∃ a z, e.kind = .wr a (Value.bits 8 z).toBytes
  | _ => True

/-- The obligation of a site's state: the event is no fault and its stores write the bytes of
their values. -/
@[expose]
def NoUbQ (P : Params) (L : Launch) (g : Nat) (d : D) : Prop :=
  ∀ (t : TState) (ins : Instr) (e : Event) (o : Option TState), (sites P L g).AtD d t →
    (sites P L g).inv d → kernel.code[(sites P L g).pc d]? = some ins → QT ixQt t →
    Fires ((sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o →
    (∀ f, e.kind ≠ .ub f) ∧ Bits d e

set_option hygiene false in
/-- Open the obligation of the state `d` at the site `hs` names. -/
macro "ixn_open" : tactic => `(tactic| (
  obtain ⟨s, el, ac, c⟩ := d
  dsimp only at hs; subst hs
  intro t ins e o hat hi hc hq hf
  obtain ⟨hpc, hsub, -, -, hF⟩ := hat
  dsimp only [sites, IxSite.pc] at hpc hsub hc hF hf hi ⊢
  obtain rfl := Option.some.inj (hc.symm.trans (by
    first
    | exact Shard5.code_store_49
    | exact Shard5.code_store_50
    | exact Shard5.code_mbarArrive_7
    | cert_code))
  dsimp only [Bits]))

set_option hygiene false in
/-- A register's fact at an opened site. -/
macro "rgq " r:num : term => `(holds_mem hF (mem_factsFrom (r := $r) (by decide +kernel)))

/-- **A butterfly shuffle is no fault.** -/
theorem noUbq_shfl (hp : Pre P L m) (d : D) {s : IxSite} (hs : d.site = s)
    (hn : s = .sA1 ∨ s = .sA2 ∨ s = .sB1 ∨ s = .sB2) : NoUbQ P L g d := by
  have hb : L.block % 32 = 0 := by rw [hp.block]
  rcases hn with rfl | rfl | rfl | rfl <;> ixn_open
  · obtain ⟨y, hy⟩ : ∃ y, t.regs 606 = some (.bits 32 y) := ⟨_, rgq 606⟩
    obtain ⟨bv, cv, recv, ok, rfl⟩ := fires_shflBfly_ok hy hb hf
    exact ⟨fun f h => (by cases h), trivial⟩
  · obtain ⟨y, hy⟩ : ∃ y, t.regs 609 = some (.bits 32 y) := ⟨_, rgq 609⟩
    obtain ⟨bv, cv, recv, ok, rfl⟩ := fires_shflBfly_ok hy hb hf
    exact ⟨fun f h => (by cases h), trivial⟩
  · obtain ⟨y, hy⟩ : ∃ y, t.regs 645 = some (.bits 32 y) := ⟨_, rgq 645⟩
    obtain ⟨bv, cv, recv, ok, rfl⟩ := fires_shflBfly_ok hy hb hf
    exact ⟨fun f h => (by cases h), trivial⟩
  · obtain ⟨y, hy⟩ : ∃ y, t.regs 648 = some (.bits 32 y) := ⟨_, rgq 648⟩
    obtain ⟨bv, cv, recv, ok, rfl⟩ := fires_shflBfly_ok hy hb hf
    exact ⟨fun f h => (by cases h), trivial⟩

/-- The address a pair load reads at. -/
@[expose]
def ldAddr (P : Params) (L : Launch) (g : Nat) (d : D) : BitVec 64 :=
  match d.site with
  | .pre => ixAddr0 P L g
  | .pf => d.c.aptr
  | .xpre => ixAddr1 P L g
  | _ => ixXad P L g d.c.xa

/-- **A pair load at an 8-aligned address is no fault.** -/
theorem noUbq_pairLd (d : D) {s : IxSite} (hs : d.site = s)
    (hn : s = .pre ∨ s = .pf ∨ s = .xpre ∨ s = .xpf)
    (hal : (truncBits 64 (ldAddr P L g d) + BitVec.ofInt 64 0).toNat % 8 = 0) :
    NoUbQ P L g d := by
  have hA : ∀ pc, (pc = 2403 ∨ pc = 2429 ∨ pc = 2501 ∨ pc = 2517) →
      Assumptions.all.any (·.ncLoads pc) = true := by
    intro pc h; rcases h with rfl | rfl | rfl | rfl <;> decide
  rcases hn with rfl | rfl | rfl | rfl <;> ixn_open <;> dsimp only [ldAddr] at hal
  · change Fires _ (loadTmpl Assumptions.all L g t .global true 32 [2974, 2973] 3033 0) e o at hf
    obtain ⟨a, ha⟩ := ncLoad2_eq (ds := [2974, 2973]) rfl (rgq 3033) hal
      (by rw [hpc]; exact hA _ (by simp))
    rw [ha] at hf
    obtain ⟨bs, -, he, -⟩ := hf
    exact ⟨fun f h => (by rw [he] at h; cases h), trivial⟩
  · change Fires _ (loadTmpl Assumptions.all L g t .global true 32 [2976, 2975] 4029 0) e o at hf
    obtain ⟨a, ha⟩ := ncLoad2_eq (ds := [2976, 2975]) rfl (rgq 4029) hal
      (by rw [hpc]; exact hA _ (by simp))
    rw [ha] at hf
    obtain ⟨bs, -, he, -⟩ := hf
    exact ⟨fun f h => (by rw [he] at h; cases h), trivial⟩
  · change Fires _ (loadTmpl Assumptions.all L g t .global true 32 [2982, 2981] 3041 0) e o at hf
    obtain ⟨a, ha⟩ := ncLoad2_eq (ds := [2982, 2981]) rfl (rgq 3041) hal
      (by rw [hpc]; exact hA _ (by simp))
    rw [ha] at hf
    obtain ⟨bs, -, he, -⟩ := hf
    exact ⟨fun f h => (by rw [he] at h; cases h), trivial⟩
  · change Fires _ (loadTmpl Assumptions.all L g t .global true 32 [2984, 2983] 3043 0) e o at hf
    obtain ⟨a, ha⟩ := ncLoad2_eq (ds := [2984, 2983]) rfl (rgq 3043) hal
      (by rw [hpc]; exact hA _ (by simp))
    rw [ha] at hf
    obtain ⟨bs, -, he, -⟩ := hf
    exact ⟨fun f h => (by rw [he] at h; cases h), trivial⟩

/-- The slot's `valid_coord_free` word is 8-byte aligned. -/
theorem free_m8 (hp : Pre P L m) (c : IxCtl) :
    (truncBits 32 (truncBits 32 (freeW L c) + BitVec.ofInt 64 0)).toNat % 8 = 0 :=
  wrap_aligned8 (m8_addi (m8_add32 (m8_sbw hp) (m8_shl3 _)) (by decide)) (by decide)

/-- The coordinate pair's store address is 8-byte aligned. -/
theorem pair_m8 (hp : Pre P L m) (c : IxCtl) :
    (truncBits 32 (truncBits 32 (pairW L g c) + BitVec.ofInt 64 221728)).toNat % 8 = 0 := by
  have h := congrArg Loc.addr (pair_loc (g := g) hp c)
  have hs := hp.sharedAlignment
  have hl := hp.sharedBase
  simp only [smLoc, wsLoc] at h
  rw [h, hl]
  omega

/-- **A poll of a slot's `valid_coord_free` word is no fault.** -/
theorem noUbq_wait (hp : Pre P L m) (d : D) {s : IxSite} (hs : d.site = s)
    (hn : s = .wA ∨ s = .wB) : NoUbQ P L g d := by
  rcases hn with rfl | rfl <;> ixn_open
  · rcases pollAtWord (by rw [hpc]; decide) (rgq 585) (rgq 586) hf with
      ⟨ok, hk⟩ | ⟨f, -, hn⟩
    · exact ⟨fun f h => (by rw [hk] at h; cases h), trivial⟩
    · exact absurd (free_m8 hp c) hn
  · rcases pollAtWord (by rw [hpc]; decide) (rgq 623) (rgq 624) hf with
      ⟨ok, hk⟩ | ⟨f, -, hn⟩
    · exact ⟨fun f h => (by rw [hk] at h; cases h), trivial⟩
    · exact absurd (free_m8 hp c) hn

/-- **A coordinate pair's store writes the bytes of its two 32-bit words.** -/
theorem noUbq_pair (hp : Pre P L m) (d : D) {s : IxSite} (hs : d.site = s)
    (hn : s = .stA ∨ s = .stB) : NoUbQ P L g d := by
  rcases hn with rfl | rfl <;> ixn_open
  · obtain ⟨y0, h0⟩ := (show ∃ y, t.regs 600 = some (.bits 32 y) from ⟨_, rgq 600⟩)
    obtain ⟨y1, h1⟩ := (show ∃ y, t.regs 604 = some (.bits 32 y) from ⟨_, rgq 604⟩)
    change Fires _ (storeTmpl L g t .shared 32 612 221728 [.reg 600, .reg 604]) e o at hf
    have hs2 : t.sub < 2 := by rw [hsub]; simpa [IxSite.elems] using hi
    obtain ⟨a, ha⟩ := stPair_eq (rgq 612) h0 h1 hs2 (pair_m8 (g := g) hp c)
    rw [ha] at hf
    simp only [Fires] at hf
    exact ⟨fun f h => (by rw [hf.1] at h; cases h), a, _, congrArg Event.kind hf.1⟩
  · obtain ⟨y0, h0⟩ := (show ∃ y, t.regs 638 = some (.bits 32 y) from ⟨_, rgq 638⟩)
    obtain ⟨y1, h1⟩ := (show ∃ y, t.regs 643 = some (.bits 32 y) from ⟨_, rgq 643⟩)
    change Fires _ (storeTmpl L g t .shared 32 651 221728 [.reg 638, .reg 643]) e o at hf
    have hs2 : t.sub < 2 := by rw [hsub]; simpa [IxSite.elems] using hi
    obtain ⟨a, ha⟩ := stPair_eq (rgq 651) h0 h1 hs2 (pair_m8 (g := g) hp c)
    rw [ha] at hf
    simp only [Fires] at hf
    exact ⟨fun f h => (by rw [hf.1] at h; cases h), a, _, congrArg Event.kind hf.1⟩

/-- **The validity byte's store writes the low byte of its word.** -/
theorem noUbq_byte (d : D) {s : IxSite} (hs : d.site = s) (hn : s = .bA ∨ s = .bB) :
    NoUbQ P L g d := by
  rcases hn with rfl | rfl <;> ixn_open
  · obtain ⟨y, hy⟩ : ∃ y, t.regs 508 = some (.bits 32 y) := ⟨_, rgq 508⟩
    change Fires _ (storeTmpl L g t .shared 8 613 221696 [.reg 508]) e o at hf
    have hs0 : t.sub = 0 := by rw [hsub]; simpa [IxSite.elems] using hi
    obtain ⟨a, ha⟩ := stByte_eq (rgq 613) hy hs0
    rw [ha] at hf
    simp only [Fires] at hf
    exact ⟨fun f h => (by rw [hf.1] at h; cases h), a, _, congrArg Event.kind hf.1⟩
  · obtain ⟨y, hy⟩ : ∃ y, t.regs 511 = some (.bits 32 y) := ⟨_, rgq 511⟩
    change Fires _ (storeTmpl L g t .shared 8 652 221696 [.reg 511]) e o at hf
    have hs0 : t.sub = 0 := by rw [hsub]; simpa [IxSite.elems] using hi
    obtain ⟨a, ha⟩ := stByte_eq (rgq 652) hy hs0
    rw [ha] at hf
    simp only [Fires] at hf
    exact ⟨fun f h => (by rw [hf.1] at h; cases h), a, _, congrArg Event.kind hf.1⟩

/-- **A length load reads its row's word.** -/
theorem noUbq_len (hp : Pre P L m) (d : D)
    (hA : d.site = .lenA → eqz64 (pw8 (P.topkLenBase.getD 0)) = false)
    (hB : d.site = .lenB → eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false)
    (hn : d.site = .lenA ∨ d.site = .lenB) : NoUbQ P L g d := by
  intro t ins e o hat hi hc _ hf
  rcases hn with hs | hs
  · obtain ⟨x, hx⟩ := len_ptr (hA hs)
    obtain ⟨bs, hr⟩ := topk_read hp hx hs hat hi hc hf
    exact ⟨fun f h => (by rw [hr.1] at h; cases h), by simp [Bits, hs]⟩
  · obtain ⟨x, hx⟩ := len_ptr (hB hs)
    obtain ⟨bs, hr⟩ := extra_read hp hx hs hat hi hc hf
    exact ⟨fun f h => (by rw [hr.1] at h; cases h), by simp [Bits, hs]⟩

/-- **The sites with an exact event** (arrival, barrier, exit) fire no fault. -/
theorem noUbq_exact (hp : Pre P L m) (d : D)
    (hn : d.site = .arrA ∨ d.site = .arrB ∨ d.site = .bar ∨ d.site = .exit) :
    NoUbQ P L g d := by
  intro t ins e o hat hi hc _ hf
  have hK := shapeK hp hat hi hc hf
  refine ⟨fun f h => ?_, by rcases hn with h | h | h | h <;> simp [Bits, h]⟩
  rcases hn with h' | h' | h' | h' <;> simp only [EvK, h'] at hK <;> rw [hK] at h <;> cases h

/-- **The index warp's states fire no undefined behaviour**, given the lengths' pointers and the
pair loads' alignment. -/
theorem noUbq_site (hp : Pre P L m) (d : D)
    (hA : d.site = .lenA → eqz64 (pw8 (P.topkLenBase.getD 0)) = false)
    (hB : d.site = .lenB → eqz64 (pw8 (P.extraTopkLenBase.getD 0)) = false)
    (hal : isLd d.site = true →
      (truncBits 64 (ldAddr P L g d) + BitVec.ofInt 64 0).toNat % 8 = 0) :
    NoUbQ P L g d := by
  have hl : ∀ s, d.site = s → isLd s = true → (truncBits 64 (ldAddr P L g d) +
      BitVec.ofInt 64 0).toNat % 8 = 0 := fun s hs h => hal (by rw [hs]; exact h)
  cases hs : d.site with
  | lenA => exact noUbq_len hp d hA hB (.inl hs)
  | lenB => exact noUbq_len hp d hA hB (.inr hs)
  | pre => exact noUbq_pairLd d hs (.inl rfl) (hl _ hs rfl)
  | pf => exact noUbq_pairLd d hs (.inr (.inl rfl)) (hl _ hs rfl)
  | xpre => exact noUbq_pairLd d hs (.inr (.inr (.inl rfl))) (hl _ hs rfl)
  | xpf => exact noUbq_pairLd d hs (.inr (.inr (.inr rfl))) (hl _ hs rfl)
  | wA => exact noUbq_wait hp d hs (.inl rfl)
  | wB => exact noUbq_wait hp d hs (.inr rfl)
  | sA1 => exact noUbq_shfl hp d hs (.inl rfl)
  | sA2 => exact noUbq_shfl hp d hs (.inr (.inl rfl))
  | sB1 => exact noUbq_shfl hp d hs (.inr (.inr (.inl rfl)))
  | sB2 => exact noUbq_shfl hp d hs (.inr (.inr (.inr rfl)))
  | stA => exact noUbq_pair hp d hs (.inl rfl)
  | stB => exact noUbq_pair hp d hs (.inr rfl)
  | bA => exact noUbq_byte d hs (.inl rfl)
  | bB => exact noUbq_byte d hs (.inr rfl)
  | arrA => exact noUbq_exact hp d (.inl hs)
  | arrB => exact noUbq_exact hp d (.inr (.inl hs))
  | bar => exact noUbq_exact hp d (.inr (.inr (.inl hs)))
  | exit => exact noUbq_exact hp d (.inr (.inr (.inr hs)))

set_option linter.unusedSimpArgs false in
/-- **The machine stops only at the exit**: an event of the site's shape that is no fault and
whose loaded words are 32-bit has a successor, unless it is the exit. -/
theorem succ_exit (d : D) {e : Event} (hK : EvK P L g d e) (hnu : ∀ f, e.kind ≠ .ub f)
    (hw : ∀ a bs, e.kind = .nc a bs → ∃ y, rebuild 3 bs = .ok (.bits 32 y))
    (hs : succ P L g d e = none) : e.kind = .exit := by
  obtain ⟨site, el, ac, c⟩ := d
  obtain ⟨pc, kd⟩ := e
  simp only at hnu hw ⊢
  cases site <;> simp only [EvK, NcEv, NcAt, PollEv, ShflEv, StoreEv] at hK <;>
    simp only [succ] at hs
  all_goals
    cases kd with
    | nc a bs =>
      obtain ⟨y, hy⟩ := hw a bs rfl
      simp_all [lenNext, ncPair, poll, shflNext, ncWordNext]
    | _ => simp_all [lenNext, ncPair, poll, shflNext, ncWordNext]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

section

public section

/-! # The strict walks of the extra loop -/

/-! # The strict walks of the main loop -/

/-! # The strict walks of the main loop -/

/-! # The strict walks of the main loop -/

/-! # The strict index walks after the lengths

`IndexWalk.lean`'s walks (`ixw_*`) as strict segments under `QT ixQt`: from pc 2366 (the lengths
known) to the event `ixLens` names, and from pc 2495 (past the main cache's blocks) to the event
`ixMainDone` names. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.V5.Cert (VTag EnvTyped)

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

/-- Past the main cache's blocks to the extra cache's first pair (pcs 2495–2500). -/
theorem qw_doneX (hP : Plain L g) (c : IxCtl) (h : scmp .ge .s c.xb (ixNblk c.l0 c.l1) = false) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2495 (factsFrom (ixLive 2495) (ixVal P L g c)) 2501
      (ixFacts P L g { c with e0 := 0, e1 := 0 } .xpre) := by
  ixq_br 2498 32 (scmp .ge .s c.xb (ixNblk c.l0 c.l1)) { c with e0 := 0, e1 := 0 }
    (mla_code% 2498) with h; ixq_seg

/-- Past the main cache's blocks to named barrier 12 (pcs 2495–2503, 2583–2584). -/
theorem qw_doneB (hP : Plain L g) (c : IxCtl) (h : scmp .ge .s c.xb (ixNblk c.l0 c.l1) = true) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2495 (factsFrom (ixLive 2495) (ixVal P L g c)) 2585
      (ixFacts P L g { c with e0 := 0, e1 := 0 } .bar) := by
  ixq_br 2498 32 (scmp .ge .s c.xb (ixNblk c.l0 c.l1)) { c with e0 := 0, e1 := 0 }
    (mla_code% 2498) with h
  ixq_br 2503 33 (scmp .ge .s c.xb (ixNblk c.l0 c.l1)) { c with e0 := 0, e1 := 0 }
    (mla_code% 2503) with h; ixq_seg

/-- **Past the main cache's blocks** (pcs 2495–2503, 2583–2584). -/
theorem qw_done (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2495 (factsFrom (ixLive 2495) (ixVal P L g c))
      (ixMainDone c).1.pc (ixFacts P L g (ixMainDone c).2 (ixMainDone c).1) := by
  cases h : scmp .ge .s c.xb (ixNblk c.l0 c.l1)
  · rw [show ixMainDone c = (.xpre, { c with e0 := 0, e1 := 0 }) by
      unfold ixMainDone; rw [h]; rfl]
    exact qw_doneX hP c h
  · rw [show ixMainDone c = (.bar, { c with e0 := 0, e1 := 0 }) by
      unfold ixMainDone; rw [h]; rfl]
    exact qw_doneB hP c h

/-- The block counts (pcs 2366–2384). -/
theorem qw_counts0 (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2366 (factsFrom (ixLive 2366) (ixVal P L g c)) 2385
      (factsFrom (ixLive 2385) (ixVal P L g { c with xb := ixNmain c.l0 })) := by
  ixq_seg

/-- The index rows' offsets and the tests (pcs 2385–2397). -/
theorem qw_counts1 (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2385
      (factsFrom (ixLive 2385) (ixVal P L g { c with xb := ixNmain c.l0 })) 2398
      (factsFrom (ixLive 2398)
        (ixVal P L g { c with xb := ixNmain c.l0, m0 := 0, m1 := 0 })) := by
  ixq_seg

/-- The block counts' tests (pcs 2366–2398), up to the branch over the first pair. -/
theorem qw_counts (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2366 (factsFrom (ixLive 2366) (ixVal P L g c)) 2398
      (factsFrom (ixLive 2398)
        (ixVal P L g { c with xb := ixNmain c.l0, m0 := 0, m1 := 0 })) :=
  TagPath.comp (qw_counts0 hP c) (qw_counts1 hP c)

/-- The lengths with a main block: on to the first pair. -/
theorem qw_pre (hP : Plain L g) (c : IxCtl) (h : scmpi .lt .s (ixNmin c.l0 c.l1) 1 = false) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2366 (factsFrom (ixLive 2366) (ixVal P L g c)) 2403
      (ixFacts P L g { c with xb := ixNmain c.l0, m0 := 0, m1 := 0 } .pre) := by
  refine TagPath.comp (qw_counts hP c) ?_
  refine typedSelectFact (r := 17) (x := .pred (scmpi .lt .s (ixNmin c.l0 c.l1) 1))
    (mem_factsFrom_eq (show 17 ∈ ixLive 2398 by decide +kernel) rfl) ?_
  ixq_bra (mla_code% 2398) with h; ixq_seg

/-- The lengths without a main block: past the main loop (pcs 2398–2409), slot and parity 0. -/
theorem qw_noMain (hP : Plain L g) (c : IxCtl) (h : scmpi .lt .s (ixNmin c.l0 c.l1) 1 = true) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2366 (factsFrom (ixLive 2366) (ixVal P L g c)) 2495
      (factsFrom (ixLive 2495)
        (ixVal P L g
          { c with xb := ixNmain c.l0, m0 := 0, m1 := 0, slot := 0, par := false })) := by
  refine TagPath.comp (qw_counts hP c) ?_
  refine typedSelectFact (r := 17) (x := .pred (scmpi .lt .s (ixNmin c.l0 c.l1) 1))
    (mem_factsFrom_eq (show 17 ∈ ixLive 2398 by decide +kernel) rfl) ?_
  ixq_bra (mla_code% 2398) with h
  ixq_br 2409 18 (scmpi .lt .s (ixNmin c.l0 c.l1) 1)
    { c with xb := ixNmain c.l0, m0 := 0, m1 := 0, slot := 0, par := false } (mla_code% 2409)
    with h; ixq_seg

/-- **After the lengths** (pcs 2366–2409): the first index pair, or past the main loop. -/
theorem qw_lens (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2366 (factsFrom (ixLive 2366) (ixVal P L g c))
      (ixLens c).1.pc (ixFacts P L g (ixLens c).2 (ixLens c).1) := by
  cases h : scmpi .lt .s (ixNmin c.l0 c.l1) 1
  · rw [show ixLens c = (.pre, { c with xb := ixNmain c.l0, m0 := 0, m1 := 0 }) by
      unfold ixLens; dsimp only; rw [h]; rfl]
    exact qw_pre hP c h
  · rw [show ixLens c = ixMainDone
        { c with xb := ixNmain c.l0, m0 := 0, m1 := 0, slot := 0, par := false } by
      unfold ixLens ixNoMain; dsimp only; rw [h]; rfl]
    exact TagPath.comp (qw_noMain hP c h) (qw_done hP _)


end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.V5.Cert (VTag EnvTyped)

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

theorem qk_topW (hP : Plain L g) (c : IxCtl) (h : scmp .ge .s (addi c.cnt 1)
    (ixNmin c.l0 c.l1) = true) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2426 (factsFrom (ixLive 2426) (ixVal P L g c)) 2446
      (ixFacts P L g { c with cnt := addi c.cnt 1 } .wA) := by
  ixq_br 2428 19 (scmp .ge .s (addi c.cnt 1) (ixNmin c.l0 c.l1)) { c with cnt := addi c.cnt 1 }
    (mla_code% 2428) with h
  exact TagPath.comp (b := 2432) (G := factsFrom (ixLive 2432) (ixVal P L g
    { c with cnt := addi c.cnt 1 })) (by ixq_seg) (qk_head hP _)

theorem qk_topP (hP : Plain L g) (c : IxCtl) (h : scmp .ge .s (addi c.cnt 1)
    (ixNmin c.l0 c.l1) = false) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2426 (factsFrom (ixLive 2426) (ixVal P L g c)) 2429
      (ixFacts P L g { c with cnt := addi c.cnt 1 } .pf) := by
  ixq_br 2428 19 (scmp .ge .s (addi c.cnt 1) (ixNmin c.l0 c.l1)) { c with cnt := addi c.cnt 1 }
    (mla_code% 2428) with h; ixq_seg

/-- **The main loop's head.** -/
theorem qk_top (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2426 (factsFrom (ixLive 2426) (ixVal P L g c))
      (mainTop c).1.pc (ixFacts P L g (mainTop c).2 (mainTop c).1) := by
  cases h : scmp .ge .s (addi c.cnt 1) (ixNmin c.l0 c.l1)
  · rw [show mainTop c = (.pf, { c with cnt := addi c.cnt 1 }) by
      unfold mainTop; dsimp only; rw [h]; rfl]
    exact qk_topP hP c h
  · rw [show mainTop c = (.wA, { c with cnt := addi c.cnt 1 }) by
      unfold mainTop; dsimp only; rw [h]; rfl]
    exact qk_topW hP c h

/-- The ring's update up to its parity's `selp`, for parity `false`. -/
theorem qringA_f (hP : Plain L g) (c : IxCtl) (hp : c.par = false) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2477 (ixFacts P L g c .arrA) 2481
      ((Regs.ixMainPhaseFlip, .pred (ixParNext c.par c.slot)) ::
        factsFrom ((ixLive 2481).erase 30) (ixVal P L g c)) := by
  obtain ⟨l0, l1, cnt, neg, slot, par, xb, xn, wpos, aptr, xa, m0, m1, n0, n1, e0, e1, f0,
    f1⟩ := c
  simp only at hp
  subst hp
  fin_cases slot <;> ixq_seg

/-- The ring's update up to its parity's `selp`, for parity `true`. -/
theorem qringA_t (hP : Plain L g) (c : IxCtl) (hp : c.par = true) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2477 (ixFacts P L g c .arrA) 2481
      ((Regs.ixMainPhaseFlip, .pred (ixParNext c.par c.slot)) ::
        factsFrom ((ixLive 2481).erase 30) (ixVal P L g c)) := by
  obtain ⟨l0, l1, cnt, neg, slot, par, xb, xn, wpos, aptr, xa, m0, m1, n0, n1, e0, e1, f0,
    f1⟩ := c
  simp only at hp
  subst hp
  fin_cases slot <;> ixq_seg

/-- The ring's update up to its parity's `selp` (the parity's test as a fact). -/
theorem qringA (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2477 (ixFacts P L g c .arrA) 2481
      ((Regs.ixMainPhaseFlip, .pred (ixParNext c.par c.slot)) ::
        factsFrom ((ixLive 2481).erase 30) (ixVal P L g c)) := by
  by_cases hp : c.par = true
  · exact qringA_t hP c hp
  · exact qringA_f hP c (by simpa using hp)

/-- The parity's `selp` and the slot's advance, for the test's value `false`. -/
theorem qringA2_f (hP : Plain L g) (c : IxCtl) (hy : ixParNext c.par c.slot = false) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2481
      ((Regs.ixMainPhaseFlip, .pred (ixParNext c.par c.slot)) ::
        factsFrom ((ixLive 2481).erase 30) (ixVal P L g c))
      2488 (factsFrom (ixLive 2488) (ixVal P L g (ring c))) := by
  obtain ⟨l0, l1, cnt, neg, slot, par, xb, xn, wpos, aptr, xa, m0, m1, n0, n1, e0, e1, f0,
    f1⟩ := c
  dsimp only [ring]
  rw [hy]
  fin_cases slot <;> ixq_seg

/-- The parity's `selp` and the slot's advance, for the test's value `true`. -/
theorem qringA2_t (hP : Plain L g) (c : IxCtl) (hy : ixParNext c.par c.slot = true) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2481
      ((Regs.ixMainPhaseFlip, .pred (ixParNext c.par c.slot)) ::
        factsFrom ((ixLive 2481).erase 30) (ixVal P L g c))
      2488 (factsFrom (ixLive 2488) (ixVal P L g (ring c))) := by
  obtain ⟨l0, l1, cnt, neg, slot, par, xb, xn, wpos, aptr, xa, m0, m1, n0, n1, e0, e1, f0,
    f1⟩ := c
  dsimp only [ring]
  rw [hy]
  fin_cases slot <;> ixq_seg

/-- The parity's `selp` on its test and the slot's advance. -/
theorem qringA2 (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2481
      ((Regs.ixMainPhaseFlip, .pred (ixParNext c.par c.slot)) ::
        factsFrom ((ixLive 2481).erase 30) (ixVal P L g c))
      2488 (factsFrom (ixLive 2488) (ixVal P L g (ring c))) := by
  by_cases hy : ixParNext c.par c.slot = true
  · exact qringA2_t hP c hy
  · exact qringA2_f hP c (by simpa using hy)


end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.V5.Cert (VTag EnvTyped)

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

/-- The ring's update up to its parity's `selp`, for parity `false`. -/
theorem qringB_f (hP : Plain L g) (c : IxCtl) (hp : c.par = false) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2566 (ixFacts P L g c .arrB) 2570
      ((Regs.ixExtraPhaseFlip, .pred (ixParNext c.par c.slot)) ::
        factsFrom ((ixLive 2570).erase 45) (ixVal P L g c)) := by
  obtain ⟨l0, l1, cnt, neg, slot, par, xb, xn, wpos, aptr, xa, m0, m1, n0, n1, e0, e1, f0,
    f1⟩ := c
  simp only at hp
  subst hp
  fin_cases slot <;> ixq_seg

/-- The ring's update up to its parity's `selp`, for parity `true`. -/
theorem qringB_t (hP : Plain L g) (c : IxCtl) (hp : c.par = true) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2566 (ixFacts P L g c .arrB) 2570
      ((Regs.ixExtraPhaseFlip, .pred (ixParNext c.par c.slot)) ::
        factsFrom ((ixLive 2570).erase 45) (ixVal P L g c)) := by
  obtain ⟨l0, l1, cnt, neg, slot, par, xb, xn, wpos, aptr, xa, m0, m1, n0, n1, e0, e1, f0,
    f1⟩ := c
  simp only at hp
  subst hp
  fin_cases slot <;> ixq_seg

/-- The ring's update up to its parity's `selp` (the parity's test as a fact). -/
theorem qringB (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2566 (ixFacts P L g c .arrB) 2570
      ((Regs.ixExtraPhaseFlip, .pred (ixParNext c.par c.slot)) ::
        factsFrom ((ixLive 2570).erase 45) (ixVal P L g c)) := by
  by_cases hp : c.par = true
  · exact qringB_t hP c hp
  · exact qringB_f hP c (by simpa using hp)

/-- The parity's `selp` and the slot's advance, for the test's value `false`. -/
theorem qringB2_f (hP : Plain L g) (c : IxCtl) (hy : ixParNext c.par c.slot = false) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2570
      ((Regs.ixExtraPhaseFlip, .pred (ixParNext c.par c.slot)) ::
        factsFrom ((ixLive 2570).erase 45) (ixVal P L g c))
      2577 (factsFrom (ixLive 2577) (ixVal P L g (ring c))) := by
  obtain ⟨l0, l1, cnt, neg, slot, par, xb, xn, wpos, aptr, xa, m0, m1, n0, n1, e0, e1, f0,
    f1⟩ := c
  dsimp only [ring]
  rw [hy]
  fin_cases slot <;> ixq_seg

/-- The parity's `selp` and the slot's advance, for the test's value `true`. -/
theorem qringB2_t (hP : Plain L g) (c : IxCtl) (hy : ixParNext c.par c.slot = true) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2570
      ((Regs.ixExtraPhaseFlip, .pred (ixParNext c.par c.slot)) ::
        factsFrom ((ixLive 2570).erase 45) (ixVal P L g c))
      2577 (factsFrom (ixLive 2577) (ixVal P L g (ring c))) := by
  obtain ⟨l0, l1, cnt, neg, slot, par, xb, xn, wpos, aptr, xa, m0, m1, n0, n1, e0, e1, f0,
    f1⟩ := c
  dsimp only [ring]
  rw [hy]
  fin_cases slot <;> ixq_seg

/-- The parity's `selp` on its test and the slot's advance. -/
theorem qringB2 (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2570
      ((Regs.ixExtraPhaseFlip, .pred (ixParNext c.par c.slot)) ::
        factsFrom ((ixLive 2570).erase 45) (ixVal P L g c))
      2577 (factsFrom (ixLive 2577) (ixVal P L g (ring c))) := by
  by_cases hy : ixParNext c.par c.slot = true
  · exact qringB2_t hP c hy
  · exact qringB2_f hP c (by simpa using hy)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.V5.Cert (VTag EnvTyped)

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

/-- The end of a main block up to its back-edge (pcs 2477–2493). -/
theorem qk_endA0 (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2477 (ixFacts P L g c .arrA) 2494
      (factsFrom (ixLive 2494) (ixVal P L g (endA c))) := by
  refine TagPath.comp (b := 2488) (G := factsFrom (ixLive 2488) (ixVal P L g (ring c)))
    (TagPath.comp (qringA hP c) (qringA2 hP c)) (by ixq_seg)

/-- **The end of a main block**: the next block's head, or past the main loop. -/
theorem qk_endA (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2477 (ixFacts P L g c .arrA)
      (mainEnd c).1.pc (ixFacts P L g (mainEnd c).2 (mainEnd c).1) := by
  refine TagPath.comp (qk_endA0 hP c) ?_
  refine typedSelectFact (r := 31) (x := .pred (scmpi .ne .b (addi c.neg 1) 0))
    (mem_factsFrom_eq (show 31 ∈ ixLive 2494 by decide +kernel) rfl) ?_
  cases h : scmpi .ne .b (addi c.neg 1) 0
  · ixq_bra (mla_code% 2494) with h
    rw [show mainEnd c = ixMainDone (endA c) by
      unfold mainEnd; dsimp only; rw [h]; rfl]
    exact TagPath.comp (b := 2495) (G := factsFrom (ixLive 2495) (ixVal P L g (endA c)))
      (by ixq_seg) (qw_done hP _)
  · ixq_bra (mla_code% 2494) with h
    rw [show mainEnd c = mainTop (endA c) by
      unfold mainEnd; dsimp only; rw [h]; rfl]
    exact TagPath.comp (b := 2426) (G := factsFrom (ixLive 2426) (ixVal P L g (endA c)))
      (by ixq_seg) (qk_top hP _)

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word
open PTX.V5.Cert (VTag EnvTyped)

set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {g : Nat}

theorem qk_xtopW (hP : Plain L g) (c : IxCtl) (h : scmp .ge .s (addi c.xb 1)
    (ixNblk c.l0 c.l1) = true) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2512 (factsFrom (ixLive 2512) (ixVal P L g c)) 2534
      (ixFacts P L g { c with xb := addi c.xb 1 } .wB) := by
  ixq_br 2514 34 (scmp .ge .s (addi c.xb 1) (ixNblk c.l0 c.l1)) { c with xb := addi c.xb 1 }
    (mla_code% 2514) with h
  exact TagPath.comp (b := 2520) (G := factsFrom (ixLive 2520) (ixVal P L g
    { c with xb := addi c.xb 1 })) (by ixq_seg) (qk_xhead hP _)

theorem qk_xtopP (hP : Plain L g) (c : IxCtl) (h : scmp .ge .s (addi c.xb 1)
    (ixNblk c.l0 c.l1) = false) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2512 (factsFrom (ixLive 2512) (ixVal P L g c)) 2517
      (ixFacts P L g { c with xb := addi c.xb 1 } .xpf) := by
  ixq_br 2514 34 (scmp .ge .s (addi c.xb 1) (ixNblk c.l0 c.l1)) { c with xb := addi c.xb 1 }
    (mla_code% 2514) with h; ixq_seg

/-- **The extra loop's head.** -/
theorem qk_xtop (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2512 (factsFrom (ixLive 2512) (ixVal P L g c))
      (xTop c).1.pc (ixFacts P L g (xTop c).2 (xTop c).1) := by
  cases h : scmp .ge .s (addi c.xb 1) (ixNblk c.l0 c.l1)
  · rw [show xTop c = (.xpf, { c with xb := addi c.xb 1 }) by
      unfold xTop; dsimp only; rw [h]; rfl]
    exact qk_xtopP hP c h
  · rw [show xTop c = (.wB, { c with xb := addi c.xb 1 }) by
      unfold xTop; dsimp only; rw [h]; rfl]
    exact qk_xtopW hP c h

/-- The end of an extra block up to its back-edge (pcs 2566–2581). -/
theorem qk_endB0 (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2566 (ixFacts P L g c .arrB) 2582
      (factsFrom (ixLive 2582) (ixVal P L g (endB c))) := by
  refine TagPath.comp (b := 2577) (G := factsFrom (ixLive 2577) (ixVal P L g (ring c)))
    (TagPath.comp (qringB hP c) (qringB2 hP c)) (by ixq_seg)

/-- **The end of an extra block**: the next block's head, or named barrier 12. -/
theorem qk_endB (hP : Plain L g) (c : IxCtl) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2566 (ixFacts P L g c .arrB)
      (xEnd c).1.pc (ixFacts P L g (xEnd c).2 (xEnd c).1) := by
  refine TagPath.comp (qk_endB0 hP c) ?_
  refine typedSelectFact (r := 46) (x := .pred (scmpi .ne .b (addi c.xn 1) 0))
    (mem_factsFrom_eq (show 46 ∈ ixLive 2582 by decide +kernel) rfl) ?_
  cases h : scmpi .ne .b (addi c.xn 1) 0
  · ixq_bra extraLoopBackCode with h
    rw [show xEnd c = (.bar, endB c) by
      unfold xEnd; dsimp only; rw [h]; rfl]
    ixq_seg
  · ixq_bra extraLoopBackCode with h
    rw [show xEnd c = xTop (endB c) by
      unfold xEnd; dsimp only; rw [h]; rfl]
    exact TagPath.comp (b := 2512) (G := factsFrom (ixLive 2512) (ixVal P L g (endB c)))
      (by ixq_seg) (qk_xtop hP _)

/-- **The extra loop's entry words.** The fall-through of the test at pc 2503 gives the extra
page size's nonzero tag (`hz`). -/
theorem qk_xentryL (hP : Plain L g) (c : IxCtl) (y0 y1 : BitVec 64)
    (h : scmp .ge .s c.xb (ixNblk c.l0 c.l1) = false)
    (hz : (pw P.extraPage).toNat % 2 ^ 32 ≠ 0) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2502
      ((2982, w32 y0) :: (2981, w32 y1) :: ixFacts P L g c .xpre) 2512
      (factsFrom (ixLive 2512) (ixVal P L g (entryB L g { c with e0 := y0, e1 := y1 }))) := by
  refine TagPath.comp (b := 2503)
    (G := factsFrom (ixLive 2503) (ixVal P L g { c with e0 := y0, e1 := y1 })) (by ixq_seg) ?_
  refine typedSelectFact (r := 33) (x := .pred (scmp .ge .s c.xb (ixNblk c.l0 c.l1)))
    (mem_factsFrom_eq (show 33 ∈ ixLive 2503 by decide +kernel) rfl) ?_
  rw [h]
  have hm : (502, Value.bits 32 (pw P.extraPage)) ∈
      factsFrom (ixLive 2503) (ixVal P L g { c with e0 := y0, e1 := y1 }) :=
    mem_factsFrom_eq (show 502 ∈ ixLive 2503 by decide +kernel) rfl
  refine TagPath.comp
    (typedBranchWithFacts (ex := [(502, .nonzero 32)]) false (mla_code% 2503) bra_rule
    noSegments.segFreePc (fun t ht => typedNonzeroFact hm hz ht) (by decide +kernel)) ?_
  ixq_seg

theorem qk_xentryB (hP : Plain L g) (c : IxCtl) (y0 y1 : BitVec 64)
    (h : scmp .ge .s c.xb (ixNblk c.l0 c.l1) = true) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2502
      ((2982, w32 y0) :: (2981, w32 y1) :: ixFacts P L g c .xpre) 2585
      (ixFacts P L g { c with e0 := y0, e1 := y1 } .bar) := by
  ixq_br 2503 33 (scmp .ge .s c.xb (ixNblk c.l0 c.l1)) { c with e0 := y0, e1 := y1 }
    (mla_code% 2503) with h; ixq_seg

/-- **After the extra cache's first pair.** -/
theorem qk_xentry (hP : Plain L g) (c : IxCtl) (y0 y1 : BitVec 64)
    (hz : scmp .ge .s c.xb (ixNblk c.l0 c.l1) = false → (pw P.extraPage).toNat % 2 ^ 32 ≠ 0) :
    TagPath kernel Assumptions.all L g (QT ixQt) 2502
      ((2982, w32 y0) :: (2981, w32 y1) :: ixFacts P L g c .xpre)
      (afterXpre L g { c with e0 := y0, e1 := y1 }).1.pc
      (ixFacts P L g (afterXpre L g { c with e0 := y0, e1 := y1 }).2
        (afterXpre L g { c with e0 := y0, e1 := y1 }).1) := by
  cases h : scmp .ge .s c.xb (ixNblk c.l0 c.l1)
  · rw [show afterXpre L g { c with e0 := y0, e1 := y1 } =
      xTop (entryB L g { c with e0 := y0, e1 := y1 }) by
      unfold afterXpre; rw [h]; rfl]
    exact TagPath.comp (qk_xentryL hP c y0 y1 h (hz h)) (qk_xtop hP _)
  · rw [show afterXpre L g { c with e0 := y0, e1 := y1 } =
      (.bar, { c with e0 := y0, e1 := y1 }) by
      unfold afterXpre; rw [h]; rfl]
    exact qk_xentryB hP c y0 y1 h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Index

end

end

-- SPDX-License-Identifier: Apache-2.0
module

import Mathlib.Tactic.IntervalCases
public import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.RefNext
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Lemmas.Hw.Tensor.LoadBox
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.CertLookup
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Generic
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.SharedAccess
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard4
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs
import Lemmas.V5.SiteStep.Sync
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.BarrierAddr
import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.TensorIssue
import Lemmas.Hw.Register.EventRegFrame

open scoped PTX.Kernels.FlashMlaSparseDecodeH64.Proof.CertLookup

section

public section

/-! # The TMA warp's obligations

Every state of the machine satisfies its UB-tolerant step obligation (`stepAt`): the site files
prove the exact ones with checked site proofs, one per site; the coordinate loads and the
gathers, which read no coordinate fact, are UB-tolerant (`StepsCoord.lean`). A hand-back state
(`leave s`) sits at an event of the idle code and stops following the lane (`stepAt_leave`):
warpgroup 1's idle code follows it from there. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A hand-back state sits at an unguarded event of the idle code and stops. -/
theorem stepAt_leave (d : D) {s : IdleSite} (hs : d.site = .leave s) :
    (sites P L g).toInline.StepAt d where
  site _ := by
    show ∃ ins, kernel.code[d.site.pc]? = some ins ∧ _
    rw [hs]
    obtain ⟨ins, hc, hl, hg⟩ := idle_event s
    exact ⟨ins, hc, hl, hg _⟩
  step _ _ _ _ _ := Or.inl (Or.inl (by simp only [succ, hs]))

/-- **Every state satisfies its UB-tolerant step obligation** (exact outside the coordinate loads
and the gathers). -/
theorem stepAt (hp : Pre P L m) (d : D) : (sites P L g).StepAt d := by
  cases hs : d.site with
  | elect => exact (stepAt_elect hp d hs).toDeferred
  | loadTopk => exact (stepAt_loadTopk d hs).toDeferred
  | loadExtra => exact (stepAt_loadExtra d hs).toDeferred
  | qWait => exact (stepAt_qWait d hs).toDeferred
  | storeWait => exact (stepAt_storeWait d hs).toDeferred
  | coordWait => exact (stepAt_coordWait d hs).toDeferred
  | rawWait => exact (stepAt_rawWait d hs).toDeferred
  | coord0 k => exact (coord_step k d (.inl hs) (coord_seg hp k))
  | coord1 k => exact (coord_step k d (.inr (.inl hs)) (coord_seg hp k))
  | coord2 k => exact (coord_step k d (.inr (.inr (.inl hs))) (coord_seg hp k))
  | coord3 k => exact (coord_step k d (.inr (.inr (.inr hs))) (coord_seg hp k))
  | gather k => exact gather_step k d hs (gather_seg k d hs)
  | rawArrive => exact (stepAt_rawArrive d hs).toDeferred
  | coordFree => exact (stepAt_coordFree d hs).toDeferred
  | outBar => exact (stepAt_outBar d hs).toDeferred
  | exit => exact (stepAt_exit d hs).toDeferred
  | leave s => exact (stepAt_leave d hs).toDeferred

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's local time

The role's states in the order of its events (`place`): the prologue's sites in program order
(`Site.ord`: the election, the two length loads, the waits on `bar_q_utccp` and
`bar_last_store_done`), then block `r`'s sites at `tmaBlk0 + stride * r + idx` (`Site.idx`: the
block's events before the site, its stage plus its reads plus its gathers; `Lib/Slots.lean`), the
CTA barrier at glued `endSlot` and the exit after it. Every step the machine follows stays (a
failed poll) or moves to a later place (`Tma/Measure.lean`), and under the reference invariant
every place is at most `top` (`place_le`).

The glued table (`Common/Time.lean`) places the role at `idleBase + 29 + place`, so that the wait
on `bar_q_utccp` (place 3) is at the slot of the MMA lane's commit (`qUtccpSlot = idleBase + 32`)
and every later state is above it. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {L : Launch} {g : Nat}

/-- A block's events before a site. -/
@[expose]
def Site.idx (s : Site) : Nat := s.stage + s.rdN + s.gN

/-- The prologue's order (a loop site at its block place). -/
@[expose]
def Site.ord : Site → Nat
  | .elect => 0
  | .loadTopk | .leave _ => 1
  | .loadExtra => 2
  | .qWait => 3
  | .storeWait => 4
  | s => 5 + s.idx

/-- The local place of the CTA barrier: glued `endSlot`. -/
@[expose]
def endPlace : Nat := endSlot - tmaOrg

/-- **The place of a state** in the role's order: a prologue site at its order, a loop site at
its block's place, the barrier and the exit after the last block. -/
@[expose]
def place (d : D) : Nat :=
  match d.site with
  | .outBar => endPlace
  | .exit => endPlace + 1
  | s => if s.inLoop then tmaBlk0 + stride * d.cnt.toNat + s.idx else s.ord

/-- **The local time of a state**: its place. -/
@[expose]
def time (d : D) : Nat := place d

/-- The largest place: the exit. -/
@[expose]
def top : Nat := endPlace + 1

/-- A block's place before its end. -/
theorem idx_le (s : Site) : s.idx ≤ 83 := by
  cases s <;> simp only [Site.idx, Site.stage, Site.rdN, Site.gN] <;>
    first | omega | (rename_i k; have := k.isLt; split_ifs <;> omega)

/-- A prologue state is at its site's order. -/
theorem place_pro {d : D} (h : ProSite d.site) : place d = d.site.ord := by
  obtain ⟨hl, hx, hb⟩ := h
  unfold place
  split
  next hs => exact absurd hs hb
  next hs => exact absurd hs hx
  next => simp only [hl, Bool.false_eq_true, ↓reduceIte]

/-- A loop state is at its block's place. -/
theorem place_loop {d : D} (h : d.site.inLoop = true) :
    place d = tmaBlk0 + stride * d.cnt.toNat + d.site.idx := by
  unfold place
  split
  next hs => rw [hs] at h; exact absurd h (by decide)
  next hs => rw [hs] at h; exact absurd h (by decide)
  next => simp only [h, ↓reduceIte]

/-- **Every place is at most `top`** at a state with the reference invariant. -/
theorem place_le {d : D} {n : Cnt → Nat} (hJ : RefCore L g d n) :
    place d ≤ top := by
  have hi := idx_le d.site
  have ho : d.site.ord ≤ 5 + d.site.idx := by cases d.site <;> simp only [Site.ord] <;> omega
  simp only [place, top, endPlace, endSlot, tmaOrg, loopBase, stride, blockCap, tmaBlk0, tmaOff,
    Site.idx, Site.stage, Site.rdN, Site.gN] at hi ho ⊢
  split
  · omega
  · omega
  · split_ifs with h
    · obtain ⟨⟨-, -, hR', hr, -⟩, -⟩ := (core_loop h).1 hJ
      omega
    · omega

/-- **The wait on `bar_q_utccp` is at place 3**, and every place from it on is at least 3. -/
theorem place_qWait {d : D} (h : d.site = .qWait) : place d = 3 := by
  rw [place_pro (by rw [h]; exact ⟨rfl, by simp, by simp⟩), h]; rfl

/-- A block's site before its arrivals is at most 81 events in. -/
theorem idx_mid (s : Site) : s.idx ≤ 81 ∨ s = .rawArrive ∨ s = .coordFree := by
  cases s <;> simp only [Site.idx, Site.stage, Site.rdN, Site.gN, reduceCtorEq, or_false,
    or_true] <;> first | omega | (rename_i k; have := k.isLt; split_ifs <;> omega)

/-- Only the arrival on `valid_coord_free` is at stage 3. -/
theorem stage_lt (s : Site) (h : s ≠ .coordFree) : s.stage < 3 := by
  cases s <;> simp only [Site.stage] <;> first | omega | exact absurd rfl h

/-- A prologue site after the election is at place at most 4. -/
theorem place_pro_le {d : D} (h : ProSite d.site) : place d ≤ 4 := by
  rw [place_pro h]
  obtain ⟨hl, hx, hb⟩ := h
  cases hs : d.site <;> rw [hs] at hl hx hb <;> simp_all [Site.ord, Site.inLoop]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's gathers land in the raw tile

Gather `k` of a block whose raw tile is `b` writes to the shared base `131072 + 36864 b + 2304 k`
of its CTA's workspace (the destination register `%r690`, `%r697`, ... is the raw tile's base
plus `2304 k`, `dstVals`), and its box, the four-row transfer of a cache map (`encodeKv`: 144
words of 4 bytes per row, no swizzle), covers 2304 bytes from the base (`gather_dst`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A 32-bit destination register as a shared address of the thread's CTA. -/
theorem dst_loc {t : TState} {r : Nat} {x : BitVec 64} (hr : t.regs r = some (.bits 32 x)) :
    sharedEffAddr L g t false r 0 = .ok ⟨.shared, g / L.block, (truncBits 32 x).toNat⟩ := by
  simp [sharedEffAddr, readReg, hr, readBits, bind, Except.bind, pure, Except.pure, truncBits]

/-- The raw tile `b`'s byte `n` as a 32-bit word. -/
theorem rawDst (hp : Pre P L m) {d : D} {b : Nat} (hb : b < 2) (hbuf : d.buf = W b)
    {n : Nat} (hn : n ≤ 165632) :
    (truncBits 32 (addi (rawB L d) (n : Int))).toNat = L.sharedBase + (36864 * b + n) := by
  have h3 := sharedBase_lt hp
  simp only [rawB, tileB, hbuf]
  rw [slotB_W hp (by omega), show (36856 : Int) = ((36856 : Nat) : Int) from rfl,
    i32_W (n := 36856) (by decide), mad32_W (by omega) (by decide) (by omega),
    addi_W (by omega) (by omega)]
  simp only [W, truncBits, BitVec.toNat_ofNat]
  omega

/-- **A gather4 load of a cache map** to the shared word `y` lands at `y` and covers 2304
unswizzled bytes. -/
theorem gather_of (hp : Pre P L m) {t : TState} {dst : Nat} {cs : List Opnd}
    {pol : Option Opnd} {pc : Nat} {e : Event} {o : Option TState} {x : Nat} {y : BitVec 64}
    {c : Nat}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpTensor false false dst 0 (.reg 3049) cs 696 0 none .fourRows pol)) e o)
    (hm : t.regs 3049 = some (.bits 64 (BitVec.ofNat 64 (P.param1Base + x))))
    (hx : x = 768 ∨ (x = 896 ∧ P.extra_topk ≠ 0))
    (hdr : t.regs dst = some (.bits 32 y)) (hy : (truncBits 32 y).toNat = L.sharedBase + c)
    {a : Nat} {s : TensorCopy.Spec} (hk : e.kind = .tensorIssue a s) :
    s.sharedBase = ⟨.shared, g / L.block, L.sharedBase + c⟩ ∧ s.descriptor.swizzle = .none ∧
      TensorTile.rows s.descriptor.box *
        (TensorTile.count s.descriptor.box 0 * s.descriptor.format.bytes) = 2304 ∧
      ∃ d0, s.descriptor = TensorMode.fourRows.transfer d0 ∧ KvMapAt P x ⟨s.outer, d0⟩ := by
  have hcp := tensorIssueCopy hf hk
  obtain ⟨hma, -, d, hd, -, hdesc, -⟩ := tensorLoadCopy_ok hcp
  have hsb := TensorCopy.tensorLoadCopy_dst hcp
  rw [dst_loc hdr, hy] at hsb
  rw [tensorMapAddress_regBits hm] at hma
  obtain rfl := (Except.ok.inj hma).symm
  have h64 : (BitVec.ofNat 64 (P.param1Base + x)).toNat = P.param1Base + x := by
    have := hp.param1Range
    simp only [BitVec.toNat_ofNat]
    omega
  rw [h64] at hd
  have hmap : KvMapAt P x ⟨s.outer, d⟩ := by
    rcases hx with rfl | ⟨rfl, hx⟩
    · rw [hp.mapKVBind] at hd
      exact .inl ⟨rfl, (Option.some.inj hd).symm⟩
    · rcases hp.mapExtraKvBind with h0 | hb
      · exact absurd h0 hx
      rw [hb] at hd
      exact .inr ⟨rfl, hx, (Option.some.inj hd).symm⟩
  refine ⟨(Except.ok.inj hsb).symm, ?_⟩
  suffices H : s.descriptor.swizzle = .none ∧ TensorTile.rows s.descriptor.box *
      (TensorTile.count s.descriptor.box 0 * s.descriptor.format.bytes) = 2304 from
    ⟨H.1, H.2, d, hdesc, hmap⟩
  rw [hdesc]
  have hgeo : ∀ y : (n : Nat) × TensorDescriptor.Descriptor n,
      y = ⟨1, mapKv P.kvBase P.numBlocks P.blockStride P.kvClass⟩ ∨
        y = ⟨1, mapExtraKv P.extraKvBase P.extraNumBlocks P.extraBlockStride P.extraKvClass⟩ →
      (TensorMode.fourRows.transfer y.2).swizzle = .none ∧
        TensorTile.rows (TensorMode.fourRows.transfer y.2).box *
          (TensorTile.count (TensorMode.fourRows.transfer y.2).box 0 *
            (TensorMode.fourRows.transfer y.2).format.bytes) = 2304 := by
    rintro y (rfl | rfl) <;>
      simp [mapKv, mapExtraKv, encodeKv, TensorMode.transfer, TensorDescriptor.Descriptor.fourRows,
        TensorTile.rows, TensorTile.rowsOf, TensorTile.count, TensorTile.step,
        TensorDescriptor.Format.bytes]
  rcases hmap with ⟨-, h⟩ | ⟨-, -, h⟩
  · exact hgeo ⟨s.outer, d⟩ (.inl h)
  · exact hgeo ⟨s.outer, d⟩ (.inr h)

set_option linter.unusedSimpArgs false in
/-- **Gather `k` lands in raw tile `b`**: its shared base is the workspace byte
`131072 + 36864 b + 2304 k` of the CTA, its box 2304 unswizzled bytes, when its block is a main
one or the extra cache is on. -/
theorem gather_dst (hp : Pre P L m) {d : D} {k : Fin 16} {t : TState} {ins : Instr}
    {e : Event} {o : Option TState} (hat : (sites P L g).AtD d t) (hs : d.site = .gather k)
    (hc : kernel.code[(sites P L g).pc d]? = some ins)
    (hf : Fires ((sites P L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e o)
    (hmain : isMain d = true ∨ P.extra_topk ≠ 0) {b : Nat} (hb : b < 2) (hbuf : d.buf = W b)
    {a : Nat} {s : TensorCopy.Spec} (hk : e.kind = .tensorIssue a s) :
    s.sharedBase = ⟨.shared, g / L.block, L.sharedBase + (36864 * b + (131072 + 2304 * k.val))⟩ ∧
      s.descriptor.swizzle = .none ∧ TensorTile.rows s.descriptor.box *
        (TensorTile.count s.descriptor.box 0 * s.descriptor.format.bytes) = 2304 ∧
      ∃ d0, s.descriptor = TensorMode.fourRows.transfer d0 ∧
        KvMapAt P (sel (isMain d) 768 896).toNat ⟨s.outer, d0⟩ := by
  have hx : (sel (isMain d) 768 896).toNat = 768 ∨
      ((sel (isMain d) 768 896).toNat = 896 ∧ P.extra_topk ≠ 0) := by
    cases hm : isMain d
    · rw [hm] at hmain
      exact .inr ⟨by simp [sel], hmain.resolve_left (by decide)⟩
    · exact .inl (by simp [sel])
  have hR := rawDst (d := d) (n := 131072 + 2304 * k.val) hp hb hbuf
    (by have := k.isLt; omega)
  tma_state d
  obtain ⟨hpc, -, -, -, hF⟩ := hat
  simp only at hs
  subst hs
  fin_cases k <;>
  · try dsimp only [sites, facts, Site.pc, coordPc, Fin.isValue, Fin.val_zero, Fin.val_one,
      Fin.val_two] at hpc hc hf hF hR ⊢
    try simp only [Nat.reduceMul, Nat.reduceAdd, ↓reduceIte, Nat.reduceEqDiff,
      Fin.val_ofNat, Nat.reduceMod, Nat.cast_ofNat] at hpc hc hf hF hR ⊢
    have hreg := registerFact hF (r := 3049) (by decide)
    simp only [valueOf, values, dstVals, valuesLoop, valuesPre,
      List.lookup, List.cons_append, List.nil_append, Option.getD_some] at hreg
    obtain rfl := Option.some.inj (hc.symm.trans (by cert_code))
    exact gather_of hp hf hreg hx (registerFact hF (by decide)) hR hk

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's events by pc class

An event of a state of the role (no hand-back, no undefined behaviour, at a pc of the role's code)
before undefined behaviour is a poll at one of the four wait sites, on its named object
(`Objs.lean`): `bar_q_utccp` and `bar_last_store_done` with parity 0 at pcs 2205 and 2209, a slot
of `coordReady` and of `rawFree` at pcs 2234 and 2245; or neither a poll nor an exit
(`ev_class`). The code at a wait site is an acquiring poll (`wait_op`). -/

/-! # The TMA warp's polls by state

A state's event (but a hand-back's) is a poll only at the four wait sites (`evK_wait_site`), and
two polls of one state name the same object with the same parity (`evK_wait_det`): the progress
row of the role (`Common/Export.lean`) reads the blocker of a waiting lane from its next event. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof

noncomputable section

variable {L : Launch} {g : Nat}

/-- **A poll is fired only at a wait site.** -/
theorem evK_wait_site {d : D} {e : Event} {l : Loc} {q : Nat} {ok a : Bool} {sc : MbarScope}
    (hl : ∀ s, d.site ≠ .leave s) (h : EvK L g d e) (hk : e.kind = .wait l q ok a sc) :
    d.site = .qWait ∨ d.site = .storeWait ∨ d.site = .coordWait ∨ d.site = .rawWait := by
  tma_state d
  obtain ⟨pc, kd⟩ := e
  simp only at hk
  subst hk
  cases s <;> simp [EvK, Poll, RdAt] at h hl ⊢

/-- **Two polls of one state name one object with one parity.** -/
theorem evK_wait_det {d : D} {e e' : Event} {l l' : Loc} {q q' : Nat} {ok ok' a a' : Bool}
    {sc sc' : MbarScope} (hl : ∀ s, d.site ≠ .leave s) (h : EvK L g d e) (h' : EvK L g d e')
    (hk : e.kind = .wait l q ok a sc) (hk' : e'.kind = .wait l' q' ok' a' sc') :
    l' = l ∧ q' = q := by
  tma_state d
  obtain ⟨pc, kd⟩ := e
  obtain ⟨pc', kd'⟩ := e'
  simp only at hk hk'
  subst hk hk'
  cases s <;> simp [EvK, Poll, RdAt] at h h' hl ⊢ <;>
    exact ⟨h'.1.trans h.1.symm, h'.2.1.trans h.2.1.symm⟩

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat} {e : Event}

/-- The pc classes of the role's events. -/
@[expose]
def PcClass (L : Launch) (g : Nat) (e : Event) : Prop :=
  (e.pc = 2205 ∧ ∃ ok, e.kind = .wait (MbarRow.loc L g .qUtccp) 0 ok true .cta) ∨
    (e.pc = 2209 ∧ ∃ ok, e.kind = .wait (MbarRow.loc L g .lastStoreDone) 0 ok true .cta) ∨
    (e.pc = 2234 ∧ ∃ b q ok, e.kind = .wait (MbarRow.loc L g (.coordReady b)) q ok true .cta) ∨
    (e.pc = 2245 ∧ ∃ b q ok, e.kind = .wait (MbarRow.loc L g (.rawFree b)) q ok true .cta) ∨
    ((∀ l q ok a sc, e.kind ≠ .wait l q ok a sc) ∧ e.kind ≠ .exit)

/-- An event that neither polls nor exits is in the last class. -/
theorem tPcClass_other {pc : Nat} {kd k' : Kind} (h : kd = k')
    (h1 : ∀ l q ok a sc, k' ≠ .wait l q ok a sc := by simp) (h2 : k' ≠ .exit := by simp) :
    PcClass L g ⟨pc, kd⟩ :=
  .inr (.inr (.inr (.inr ⟨h ▸ h1, h ▸ h2⟩)))

/-- **The event of a TMA state by its pc class.** -/
theorem ev_class (hp : Pre P L m) {d : D} {n : Cnt → Nat} (hR : Ref L g d n) (hu : n .ub = 0)
    (hl : ∀ s, d.site ≠ .leave s) (hev : Ev L g d e) (hub : ∀ f, e.kind ≠ .ub f)
    (hpc0 : e.pc < 2332) : PcClass L g e := by
  obtain ⟨hpc, hk⟩ := hev
  have hc := hR hu
  obtain ⟨pc, kd⟩ := e
  simp only at hpc hk hub ⊢
  subst hpc
  tma_state d
  cases s with
  | qWait =>
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · exact .inl ⟨rfl, ok, hk.trans (by rw [qUtW_loc hp]; rfl)⟩
    · exact absurd hk (hub f)
  | storeWait =>
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · exact .inr (.inl ⟨rfl, ok, hk.trans (by rw [lastW_loc hp]; rfl)⟩)
    · exact absurd hk (hub f)
  | coordWait =>
    obtain ⟨⟨-, -, -, -, -, -, hslot, -, -, -⟩, -⟩ := (core_loop rfl).mp hc
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · refine .inr (.inr (.inl ⟨rfl, MbarRow.slot4 cnt.toNat,
        (truncBits 32
          (prW ⟨.coordWait, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩)).toNat % 2, ok,
        hk.trans ?_⟩))
      rw [ready_of hslot, ← ready_loc hp (MbarRow.slot4 cnt.toNat)]
      rfl
    · exact absurd hk (hub f)
  | rawWait =>
    obtain ⟨⟨-, -, -, -, -, hbuf, -, -, -, -⟩, -⟩ := (core_loop rfl).mp hc
    rcases hk with ⟨ok, hk⟩ | ⟨f, hk⟩
    · refine .inr (.inr (.inr (.inl ⟨rfl, MbarRow.slot2 cnt.toNat,
        (truncBits 32
          (pfW ⟨.rawWait, l0, l1, neg, cnt, buf, slot, pf, pr, ac, cp, cq⟩)).toNat % 2, ok,
        hk.trans ?_⟩)))
      rw [free_of hbuf, ← free_loc hp (MbarRow.slot2 cnt.toNat)]
      rfl
    · exact absurd hk (hub f)
  | exit => simp [Site.pc] at hpc0
  | leave s => exact absurd rfl (hl s)
  | elect =>
    rcases hk with ⟨_, _, hk⟩ | ⟨f, hk⟩
    · exact tPcClass_other hk
    · exact absurd hk (hub f)
  | loadTopk | loadExtra =>
    rcases hk with ⟨_, _, hk⟩ | ⟨f, hk⟩
    · exact tPcClass_other hk
    · exact absurd hk (hub f)
  | coord0 _ | coord1 _ | coord2 _ | coord3 _ =>
    rcases hk with ⟨_, _, hk, -⟩ | ⟨f, hk⟩
    · exact tPcClass_other hk
    · exact absurd hk (hub f)
  | gather _ =>
    rcases hk with ⟨_, _, hk, -⟩ | ⟨f, hk⟩
    · exact tPcClass_other hk
    · exact absurd hk (hub f)
  | rawArrive | coordFree | outBar => exact tPcClass_other hk

/-- **The code at a wait site is an acquiring poll.** -/
theorem wait_op {d : D}
    (hw : d.site = .qWait ∨ d.site = .storeWait ∨ d.site = .coordWait ∨ d.site = .rawWait) :
    ∀ ins, kernel.code[d.site.pc]? = some ins → VProgress.waitOp ins.op = true := by
  intro ins hc
  rcases hw with h | h | h | h <;> rw [h] at hc <;> simp only [Site.pc] at hc <;>
    obtain rfl := Option.some.inj (hc.symm.trans (by cert_code)) <;> rfl

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's termination measure

The measure of a state is its place capped at `top` (`measure`, at most `top`). A step the machine
follows from a state with the reference invariant stays (a failed poll) or moves to a later place
(`place_step`): inside a block a step adds one event to the block's place (`Site.idx`), the
block's end moves to the next block's first place or the barrier. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {g : Nat}

attribute [local simp] tmaBlk0 endPlace endSlot tmaOrg loopBase tmaOff stride blockCap

/-- **The TMA warp's measure.** -/
@[expose]
def measure (d : D) : Nat := min (place d) top

theorem measure_le (d : D) : measure d ≤ top := Nat.min_le_right _ _

/-- A state off the election is after it. -/
theorem place_pos {d : D} (h : d.site ≠ .elect) : 0 < place d := by
  unfold place
  split
  · simp
  · simp
  · split_ifs
    · simp
    · cases hx : d.site <;> simp only [Site.ord] <;> first | omega | exact absurd hx h

/-- A step inside a block to the next event of the block. -/
theorem place_in {d d' : D} (hd : d.site.inLoop = true) (hd' : d'.site.inLoop = true)
    (hc : d'.cnt = d.cnt) (hi : d'.site.idx = d.site.idx + 1) : place d < place d' := by
  rw [place_loop hd, place_loop hd', hc, hi]
  omega

/-- A poll: the same state at a failed poll (which does not count), or its next site at a later
place. -/
theorem poll_place {d d' d₁ : D} {e : Event} (hlt : place d < place d₁)
    (hn : poll d e d₁ = some (some d')) : (d' = d ∧ e.counts = false) ∨ place d < place d' := by
  obtain ⟨pc, kd⟩ := e
  unfold poll at hn
  split at hn
  next l q ok a sc hk =>
    simp only at hk
    subst hk
    cases ok <;> simp only [Option.some.injEq, Bool.false_eq_true, ↓reduceIte] at hn <;> subst hn
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr hlt
  · cases hn

/-- **Every step the machine follows** stays at a failed poll or moves to a later place. -/
theorem place_step {d d' : D} {n : Cnt → Nat} {e : Event} (hJ : RefCore L g d n)
    (hn : succ P L g d e = some (some d')) : (d' = d ∧ e.counts = false) ∨ place d < place d' := by
  have hp0 : ∀ s, d.site = s → ProSite s → place d = s.ord := fun s hs h =>
    by rw [place_pro (hs ▸ h), hs]
  cases hs : d.site with
  | exit | leave _ => simp [succ, hs] at hn
  | elect =>
    simp only [succ, hs, electNext] at hn
    split at hn
    · simp only [Option.some.injEq] at hn
      subst hn
      refine .inr ?_
      rw [hp0 _ hs ⟨rfl, by simp, by simp⟩]
      apply place_pos
      split_ifs
      · simp only [leadNext, afterTopk, lensD]
        split_ifs <;> simp
      · simp
    · cases hn
  | loadTopk | loadExtra =>
    simp only [succ, hs] at hn
    obtain ⟨x, rfl⟩ := word_next hn
    refine .inr ?_
    rw [hp0 _ hs ⟨rfl, by simp, by simp⟩]
    first
    | (simp only [afterTopk, lensD]; split_ifs <;> simp [place, Site.ord, Site.inLoop])
    | simp [lensD, place, Site.ord, Site.inLoop]
  | qWait =>
    simp only [succ, hs] at hn
    refine poll_place ?_ hn
    rw [hp0 _ hs ⟨rfl, by simp, by simp⟩]
    simp [place, Site.ord, Site.inLoop]
  | storeWait =>
    simp only [succ, hs] at hn
    refine poll_place ?_ hn
    rw [hp0 _ hs ⟨rfl, by simp, by simp⟩]
    unfold loopEntry
    split_ifs with h
    · simp [place, Site.ord]
    · have h0 : (i32 0).toNat = 0 := by decide
      simp [place, Site.inLoop, Site.idx, Site.stage, Site.rdN, Site.gN, Site.ord, h0]
  | coordWait =>
    simp only [succ, hs] at hn
    exact poll_place (d₁ := { d with site := .rawWait })
      (place_in (by rw [hs]; rfl) rfl rfl (by rw [hs]; rfl)) hn
  | rawWait =>
    simp only [succ, hs] at hn
    exact poll_place (d₁ := { d with site := .coord0 0 })
      (place_in (by rw [hs]; rfl) rfl rfl (by rw [hs]; rfl)) hn
  | coord0 k | coord1 k | coord2 k | coord3 k =>
    simp only [succ, hs] at hn
    obtain ⟨x, rfl⟩ := rd_next hn
    refine .inr (place_in (by rw [hs]; rfl) ?_ rfl ?_)
    · first | rfl | (show (afterCoord k).inLoop = true; unfold afterCoord; split_ifs <;> rfl)
    · obtain ⟨p1, p2, p3⟩ := coord_places k
      first
      | (simp only [Site.idx, hs, Site.stage, Site.rdN, Site.gN]; omega)
      | (simp only [hs, afterQuad_site]; rw [Site.idx, Site.idx, p1, p2, p3]
         simp only [Site.stage, Site.rdN, Site.gN]; omega)
  | gather k =>
    simp only [succ, hs, Option.some.injEq] at hn
    subst hn
    obtain ⟨p1, p2, p3⟩ := gather_places k
    refine .inr (place_in (by rw [hs]; rfl) ?_ rfl ?_)
    · show (afterGather k).inLoop = true
      unfold afterGather; split_ifs <;> rfl
    · simp only [hs]
      rw [Site.idx, Site.idx, p1, p2, p3]
      simp only [Site.stage, Site.gN]
      omega
  | rawArrive =>
    simp only [succ, hs, Option.some.injEq] at hn
    subst hn
    exact .inr (place_in (by rw [hs]; rfl) rfl rfl (by rw [hs]; rfl))
  | outBar =>
    simp only [succ, hs, Option.some.injEq] at hn
    subst hn
    refine .inr ?_
    unfold place
    simp [hs]
  | coordFree =>
    simp only [succ, hs, Option.some.injEq] at hn
    subst hn
    refine .inr ?_
    have hd : d.site.inLoop = true := by rw [hs]; rfl
    obtain ⟨⟨-, -, hR, hr, hcnt, hbuf, hslot, hpf, hpr, hneg⟩, -⟩ := (core_loop hd).1 hJ
    obtain ⟨e1, -, -, -, -, -, e7⟩ := block_end hr hR hcnt hbuf hslot hpf hpr hneg
    rw [place_loop hd, hs]
    have hw : (W (d.cnt.toNat + 1)).toNat = d.cnt.toNat + 1 := toNat_W (by omega)
    unfold loopEnd
    simp only [e7]
    split_ifs with hc
    · rw [place_loop rfl]
      simp only [e1, hw, Site.idx, Site.stage, Site.rdN, Site.gN, stride]
      omega
    · simp at hc
      simp only [place, Site.idx, Site.stage, Site.rdN, Site.gN, tmaBlk0, endPlace, endSlot,
        tmaOrg, loopBase, tmaOff, stride, blockCap]
      omega

/-- **The measure along a step** between states with the reference invariant: it never falls and
a counted event raises it. -/
theorem measure_step {d d' : D} {n n' : Cnt → Nat} {e : Event} (hJ : RefCore L g d n)
    (hJ' : RefCore L g d' n') (hn : succ P L g d e = some (some d')) :
    measure d ≤ measure d' ∧ (e.counts = true → measure d < measure d') := by
  have hle := place_le hJ'
  rcases place_step hJ hn with ⟨rfl, hc⟩ | hlt
  · exact ⟨Nat.le_refl _, fun h => by rw [hc] at h; cases h⟩
  · unfold measure
    omega

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's strict steps

`stepFor_site` proves `V5.SiteMachine.StepFor` at every TMA warp state for a given event. The
exact obligations (`Steps.lean`) are strict already; the coordinate loads and the gathers, whose
obligations tolerate faults, are strict for an event whose bytes rebuild, with the segments
after them strict (`coord_segF`, `gather_segF`); a gather's
event is a plain issue. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- A strict segment of the TMA warp, closed by the table's terms. -/
macro "tma_segF" : tactic => `(tactic| (
  try simp only [facts, Site.pc, coordPc, afterCoord, afterGather, Fin.isValue,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceMul, Nat.reduceAdd, ↓reduceIte,
    Nat.reduceEqDiff, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Nat.reduceSub, Fin.reduceAdd,
    Fin.val_ofNat, Fin.coe_ofNat_eq_mod, Nat.reduceMod]
  cert_span using tma_seg))

/-- **The segment after gather `k`** is strict. -/
theorem gather_segF (k : Fin 16) (d : D) (hs : d.site = .gather k) :
    ∃ n, Seg kernel Assumptions.all L g n ((Site.gather k).pc + 1) (facts P L g d)
      (afterGather k).pc (facts P L g { d with site := afterGather k }) := by
  tma_state d
  dsimp only at hs
  subst hs
  fin_cases k <;> tma_segF

/-- **From the second quadruple's last element to the first gather**, strict. -/
theorem land_g0F (hp : Pre P L m) (d : D) (v : Value) :
    ∃ n, Seg kernel Assumptions.all L g n 2255
      (factsFrom (Regs.liveBefore 2255) (valueOf P L g (afterQuad d 1 v))) 2259
      (facts P L g (afterQuad d 1 v)) := by
  have h2 : Seg kernel Assumptions.all L g 1 2255
      (factsFrom (Regs.liveBefore 2255) (valueOf P L g (afterQuad d 1 v))) 2256
      ((Regs.tmaParam1, .ptr 64 true (.param (param "1")) 0) ::
        factsFrom (Regs.liveBefore 2255) (valueOf P L g (afterQuad d 1 v))) :=
      fun t ht =>
    ⟨_, run_cvtaParam (pc := 2255) (mla_code% 2255) ht
      (holds_mem (atHolds ht) (r := 2990) (mem_factsFrom (by decide))),
      At.set ht (not_mem_factsFrom (by decide))⟩
  have h3 : Seg kernel Assumptions.all L g 1 2256
      ((Regs.tmaParam1, .ptr 64 true (.param (param "1")) 0) ::
        factsFrom (Regs.liveBefore 2255) (valueOf P L g (afterQuad d 1 v))) 2257
      ((3049, .bits 64
        (BitVec.ofNat 64 (P.param1Base + (sel (scmp .lt .u d.cnt (nmain d.l0)) 768 896).toNat))) ::
        (Regs.tmaParam1, .ptr 64 true (.param (param "1")) 0) ::
        factsFrom (Regs.liveBefore 2255) (valueOf P L g (afterQuad d 1 v))) :=
      fun t ht =>
    ⟨_, run_paramAddReg (pc := 2256) (mla_code% 2256) ht (by decide)
      (holds_mem (atHolds ht) (List.mem_cons_self ..))
      (holds_mem (atHolds ht) (r := 3051) (List.mem_cons_of_mem _ (mem_factsFrom (by decide))))
      hp.param1Object, At.set ht (by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · decide
        · exact not_mem_factsFrom (by decide) q hq)⟩
  have h4 : ∃ n, Seg kernel Assumptions.all L g n 2257
      ((3049, .bits 64
        (BitVec.ofNat 64 (P.param1Base + (sel (scmp .lt .u d.cnt (nmain d.l0)) 768 896).toNat))) ::
        (Regs.tmaParam1, .ptr 64 true (.param (param "1")) 0) ::
        factsFrom (Regs.liveBefore 2255) (valueOf P L g (afterQuad d 1 v))) 2259
      (facts P L g (afterQuad d 1 v)) := by
    tma_segF
  exact certThen ⟨2, h2.comp h3⟩ h4

/-- **The segment after the load of quadruple `k`** is strict. -/
theorem coord_segF (hp : Pre P L m) (k : Fin 16) (d : D) (hs : d.site = .coord3 k) (v : Value) :
    ∃ n, Seg kernel Assumptions.all L g n (coordPc k + 1)
      (factsFrom (Regs.liveBefore (coordPc k + 1)) (valueOf P L g (afterQuad d k v)))
      (afterCoord k).pc (facts P L g (afterQuad d k v)) := by
  tma_state d
  dsimp only at hs
  subst hs
  fin_cases k
  · tma_segF
  · exact land_g0F hp _ v
  all_goals tma_segF

/-- **An element of the load of quadruple `k`, strict** for an event whose bytes rebuild. -/
theorem coord_stepFor (hp : Pre P L m) (k : Fin 16) (d : D)
    (hs : d.site = .coord0 k ∨ d.site = .coord1 k ∨ d.site = .coord2 k ∨ d.site = .coord3 k)
    (e : Event)
    (hrb : ∀ x bs, e = ⟨(sites P L g).pc d, .rd x bs⟩ → ∃ v, rebuild 3 bs = .ok v) :
    (sites P L g).StepFor d e := by
  obtain ⟨a, hc, _, hk, hnc, he, hreg⟩ := coord_code k
  have hlen : a.regs.length = 4 := by rw [hreg]; fin_cases k <;> rfl
  have hpc : d.site.pc = coordPc k := by
    rcases hs with h | h | h | h <;> rw [h] <;> rfl
  intro t u ins hat _ hc' hf
  have hc'' : kernel.code[d.site.pc]? = some ⟨none, .mem a⟩ := hpc ▸ hc
  obtain rfl := Option.some.inj (hc'.symm.trans hc'')
  obtain ⟨acc, bs, rfl, rfl⟩ := readFiring hk hnc hf he
  obtain ⟨v, hv⟩ := hrb acc bs rfl
  have step {d' : D}
      (hn : succ P L g d ⟨d.site.pc, .rd acc bs⟩ = some (some d'))
      (hpc' : d'.site.pc = d.site.pc) (hsub' : d'.site.sub = d.site.sub + 1)
      (hacc' : accOf d' = accOf d ++ [v]) (hregs : facts P L g d' = facts P L g d)
      (hmid : d.site.sub + 1 < 4) :
      ∃ d' t', (sites P L g).next d ⟨d.site.pc, .rd acc bs⟩ = some (some d') ∧
        Relation.ReflTransGen (Tau kernel Assumptions.all L g) (afterLoad t a.regs bs) t' ∧
        (sites P L g).AtD d' t' ∧ (sites P L g).inv d' := by
    have hm : t.sub + 1 < a.regs.length := by rw [hat.2.1, hlen]; exact hmid
    have hl : afterLoad t a.regs bs = { t with sub := t.sub + 1, acc := t.acc ++ [v] } := by
      simp [afterLoad, hv, hm]
    exact ⟨d', _, hn, .refl, by
      rw [hl]
      exact ⟨hat.1.trans hpc'.symm, (congrArg (· + 1) hat.2.1).trans hsub'.symm,
        (congrArg (· ++ [v]) hat.2.2.1).trans hacc'.symm, hat.2.2.2.1,
        hregs.symm ▸ hat.2.2.2.2⟩, trivial⟩
  rcases hs with h | h | h | h
  · refine .inl (.inr (step (d' := { d with site := .coord1 k, ac := { d.ac with w0 := v } })
      ?_ ?_ ?_ ?_ ?_ ?_))
    · simp [succ, h, rdAny, hv, Except.toOption]
    · simp only [h]; rfl
    · simp only [h]; rfl
    · simp only [accOf, h]; rfl
    · cases d
      dsimp only at h
      subst h
      rfl
    · simp only [h, Site.sub]; decide
  · refine .inl (.inr (step (d' := { d with site := .coord2 k, ac := { d.ac with w1 := v } })
      ?_ ?_ ?_ ?_ ?_ ?_))
    · simp [succ, h, rdAny, hv, Except.toOption]
    · simp only [h]; rfl
    · simp only [h]; rfl
    · simp only [accOf, h]; rfl
    · cases d
      dsimp only at h
      subst h
      rfl
    · simp only [h, Site.sub]; decide
  · refine .inl (.inr (step (d' := { d with site := .coord3 k, ac := { d.ac with w2 := v } })
      ?_ ?_ ?_ ?_ ?_ ?_))
    · simp [succ, h, rdAny, hv, Except.toOption]
    · simp only [h]; rfl
    · simp only [h]; rfl
    · simp only [accOf, h]; rfl
    · cases d
      dsimp only at h
      subst h
      rfl
    · simp only [h, Site.sub]; decide
  · have hm : ¬ t.sub + 1 < a.regs.length := by
      rw [hat.2.1, hlen]
      simp only [h, Site.sub]; decide
    let u := setRegs t a.regs (t.acc ++ [v])
    have hu : afterLoad t a.regs bs = { u with pc := t.pc + 1, sub := 0, acc := [] } := by
      simp [afterLoad, hv, hm, u]
    have hnd : a.regs.Nodup := by rw [hreg]; exact ldRegs_nodup k
    have hz : Holds u.regs (a.regs.zip (t.acc ++ [v])) :=
      coordRegFacts t a.regs (t.acc ++ [v]) hnd
    rw [hat.2.2.1, hreg] at hz
    have hAt : At (afterLoad t a.regs bs) (coordPc k + 1)
        (factsFrom (Regs.liveBefore (coordPc k + 1)) (valueOf P L g (afterQuad d k v))) := by
      rw [hu]
      obtain ⟨_, _, _, hfault⟩ := setRegsPreservesControl t a.regs (t.acc ++ [v])
      refine ⟨congrArg (· + 1) (hat.1.trans hpc), rfl, rfl, hfault.trans hat.2.2.2.1, ?_⟩
      apply holds_of_pointwise
      intro r hr
      change u.regs r = _
      by_cases hin : r ∈ ldRegs k
      · exact holds_mem hz (value_new k _ h v r hr hin)
      · have hlive := (live_regs k r hr).resolve_left hin
        rw [value_old k _ h v r hr hin, show u = setRegs t a.regs (t.acc ++ [v]) from rfl,
          PTX.EventFrame.setRegs_regs_of_not_mem (by simpa only [hreg] using hin)]
        exact holds_mem hat.2.2.2.2 (mem_factsFrom (show r ∈ tmaLive d.site.pc by
          rw [hpc]; exact hlive))
    obtain ⟨_, hseg⟩ := coord_segF hp k d h v
    obtain ⟨t', hr, ht⟩ := hseg _ hAt
    have hsub : (afterCoord k).sub = 0 := by unfold afterCoord; split <;> rfl
    have hacc : accOf (afterQuad d k v) = [] := by
      unfold accOf
      rw [afterQuad_site]
      unfold afterCoord
      split_ifs <;> rfl
    exact .inl (.inr ⟨afterQuad d k v, t',
      by simp [sites, succ, h, rdAny, hv, Except.toOption], V5.Core.run_rtg hr,
      ⟨ht.1, ht.2.1.trans hsub.symm, ht.2.2.1.trans hacc.symm,
        ht.2.2.2.1, ht.2.2.2.2⟩, trivial⟩)

/-- Gather continues past its issue with the control registers checked by the local path. -/
theorem gather_stepFor (k : Fin 16) (d : D) (hs : d.site = .gather k) (e : Event) :
    (sites P L g).StepFor d e := by
  obtain ⟨op, hc, _, ha⟩ := gather_code (L := L) (g := g) k
  intro t u ins hat _ hci hf
  have hci' : kernel.code[d.site.pc]? = some ⟨none, op⟩ := (congrArg Site.pc hs).symm ▸ hc
  obtain rfl := Option.some.inj (hci.symm.trans hci')
  obtain rfl := ha (by rw [← hs]; exact hf)
  have hsub : d.site.sub = 0 := by rw [hs]; rfl
  have hacc : accOf d = [] := by rw [accOf, hs]
  have ht : At t (Site.gather k).pc (facts P L g d) :=
    ⟨hat.1.trans (congrArg Site.pc hs), hat.2.1.trans hsub, hat.2.2.1.trans hacc,
      hat.2.2.2⟩
  obtain ⟨n, hpath⟩ := gather_segF k d hs
  obtain ⟨v, hrun, hv⟩ := hpath _ ht.next
  let dn := { d with site := afterGather k }
  have hdn : dn.site.sub = 0 := by simp only [dn]; unfold afterGather; split_ifs <;> rfl
  have hdn' : accOf dn = [] := by rw [accOf]; simp only [dn]; unfold afterGather; split_ifs <;> rfl
  exact .inl (.inr ⟨dn, v, by simp [sites, succ, hs, dn], V5.Core.run_rtg hrun,
    ⟨hv.1, hv.2.1.trans hdn.symm, hv.2.2.1.trans hdn'.symm, hv.2.2.2⟩, trivial⟩)

/-- **Every state of the TMA warp is strict for an event**, a coordinate element's bytes
rebuilding a value. -/
theorem stepFor_site (hp : Pre P L m) (d : D) (e : Event)
    (hrb : (∃ k, d.site = .coord0 k ∨ d.site = .coord1 k ∨ d.site = .coord2 k ∨
        d.site = .coord3 k) →
      ∀ x bs, e = ⟨(sites P L g).pc d, .rd x bs⟩ → ∃ v, rebuild 3 bs = .ok v) :
    (sites P L g).StepFor d e := by
  cases hs : d.site with
  | elect => exact fun {_ _} ins ha hi hc hf => (stepAt_elect hp d hs).step ins ha hi hc hf
  | loadTopk => exact fun {_ _} ins ha hi hc hf => (stepAt_loadTopk d hs).step ins ha hi hc hf
  | loadExtra => exact fun {_ _} ins ha hi hc hf => (stepAt_loadExtra d hs).step ins ha hi hc hf
  | qWait => exact fun {_ _} ins ha hi hc hf => (stepAt_qWait d hs).step ins ha hi hc hf
  | storeWait => exact fun {_ _} ins ha hi hc hf => (stepAt_storeWait d hs).step ins ha hi hc hf
  | coordWait => exact fun {_ _} ins ha hi hc hf => (stepAt_coordWait d hs).step ins ha hi hc hf
  | rawWait => exact fun {_ _} ins ha hi hc hf => (stepAt_rawWait d hs).step ins ha hi hc hf
  | coord0 k => exact coord_stepFor hp k d (.inl hs) e (hrb ⟨k, .inl hs⟩)
  | coord1 k => exact coord_stepFor hp k d (.inr (.inl hs)) e (hrb ⟨k, .inr (.inl hs)⟩)
  | coord2 k =>
    exact coord_stepFor hp k d (.inr (.inr (.inl hs))) e (hrb ⟨k, .inr (.inr (.inl hs))⟩)
  | coord3 k =>
    exact coord_stepFor hp k d (.inr (.inr (.inr hs))) e (hrb ⟨k, .inr (.inr (.inr hs))⟩)
  | gather k => exact gather_stepFor k d hs e
  | rawArrive => exact fun {_ _} ins ha hi hc hf => (stepAt_rawArrive d hs).step ins ha hi hc hf
  | coordFree => exact fun {_ _} ins ha hi hc hf => (stepAt_coordFree d hs).step ins ha hi hc hf
  | outBar => exact fun {_ _} ins ha hi hc hf => (stepAt_outBar d hs).step ins ha hi hc hf
  | exit => exact fun {_ _} ins ha hi hc hf => (stepAt_exit d hs).step ins ha hi hc hf
  | leave s => exact fun {_ _} ins ha hi hc hf => (stepAt_leave d hs).step ins ha hi hc hf

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

section

public section

/-! # The TMA warp's gathers fire no undefined behaviour

-- domain: consistent

A gather4 load reads a cache map of `param_1` (the main one, or the extra one when the extra cache
is on), writes the thread's CTA's raw tile at an address multiple of 128, signals the raw tile's
barrier and takes the column `0` and the four row words the coordinate loads kept, which read as
32-bit words (`CoordInv`). -/

/-! # The TMA warp's states fire no undefined behaviour: the operand checks

-- domain: consistent

One declaration per site family: the event fired from the state is no fault. The election's mask
is the full warp; a length load reads the row's word through a set pointer (`Tma.topk_read`); the
polls name 8-byte aligned words; a coordinate element reads at a 16-byte aligned address. -/

/-! # The coordinate words the TMA state keeps are 32-bit words

`CoordInv d`: at a coordinate load of quadruple `k >= 1` the last loaded quadruple (`cq`) is four
32-bit words, the elements already loaded (`ac`) are 32-bit words, and at a gather both kept
quadruples are. A coordinate element's loaded value is a 32-bit word when its bytes rebuild one
(`coordInv_succ`), so the invariant is kept along the lane's states; the gathers' coordinate
registers then read as 32-bit words (`Tma/NoUbGather.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof

noncomputable section

/-- A 32-bit word. -/
@[expose]
def Bits32 (v : Value) : Prop := ∃ z, v = .bits 32 z

/-- A quadruple of 32-bit words. -/
@[expose]
def QuadBits (q : Quad) : Prop := Bits32 q.w0 ∧ Bits32 q.w1 ∧ Bits32 q.w2 ∧ Bits32 q.w3

/-- **The coordinate words are 32-bit words** where the machine reads them. -/
@[expose]
def CoordInv (d : D) : Prop :=
  match d.site with
  | .coord0 k => 1 ≤ k.val → QuadBits d.cq
  | .coord1 k => (1 ≤ k.val → QuadBits d.cq) ∧ Bits32 d.ac.w0
  | .coord2 k => (1 ≤ k.val → QuadBits d.cq) ∧ Bits32 d.ac.w0 ∧ Bits32 d.ac.w1
  | .coord3 k => (1 ≤ k.val → QuadBits d.cq) ∧ Bits32 d.ac.w0 ∧ Bits32 d.ac.w1 ∧ Bits32 d.ac.w2
  | .gather _ => QuadBits d.cp ∧ QuadBits d.cq
  | _ => True

variable {P : Params} {L : Launch} {g : Nat}

/-- A coordinate element's successor holds the 32-bit word its bytes rebuild. -/
theorem rdAny_bits {e : Event} {F : Value → D} {a : D}
    (hrd : ∀ x bs, e.kind = .rd x bs → ∃ z, rebuild 3 bs = .ok (.bits 32 z))
    (h : rdAny e F = some (some a)) : ∃ z, a = F (.bits 32 z) := by
  unfold rdAny at h
  split at h
  · rename_i x bs hk
    obtain ⟨z, hz⟩ := hrd x bs hk
    simp only [hz, Except.toOption, Option.getD_some, Option.some.injEq] at h
    exact ⟨z, h.symm⟩
  · cases h

theorem poll_succ {d d' a : D} {e : Event} (h : poll d e d' = some (some a)) :
    a = d ∨ a = d' := by
  unfold poll at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    split <;> simp
  · cases h

theorem ncWord_succ {e : Event} {F : BitVec 64 → D} {a : D}
    (h : ncWord e F = some (some a)) : ∃ x, a = F x := by
  unfold ncWord at h
  split at h
  · split at h
    · unfold word32 at h
      split at h
      · simp only [Option.some.injEq] at h
        exact ⟨_, h.symm⟩
      · cases h
    · cases h
  · cases h

theorem electNext_succ {d a : D} {e : Event} (h : electNext P L g d e = some (some a)) :
    a = leadNext P L g d ∨ ∃ s, a = { d with site := .leave s } := by
  unfold electNext at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    split
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
  · cases h

/-- A state whose invariant is vacuous: no gather and no load past the first quadruple's. -/
@[expose]
def Free (d : D) : Prop :=
  match d.site with
  | .coord0 k => k.val = 0
  | .coord1 _ | .coord2 _ | .coord3 _ | .gather _ => False
  | _ => True

theorem coordInv_of_free {d : D} (h : Free d) : CoordInv d := by
  unfold Free at h
  unfold CoordInv
  split <;> simp_all

/-- A coordinate load's site. -/
@[expose]
def IsCoord (s : Site) : Prop :=
  ∃ k, s = .coord0 k ∨ s = .coord1 k ∨ s = .coord2 k ∨ s = .coord3 k

/-- **The invariant is kept by a step** whose coordinate elements rebuild 32-bit words. -/
theorem coordInv_succ {d a : D} {f : Event} (hI : CoordInv d)
    (hrd : IsCoord d.site → ∀ x bs, f.kind = .rd x bs → ∃ z, rebuild 3 bs = .ok (.bits 32 z))
    (ha : succ P L g d f = some (some a)) : CoordInv a := by
  tma_state d
  cases s <;> simp only [succ] at ha
  case coord0 k =>
    obtain ⟨z, rfl⟩ := rdAny_bits (hrd ⟨k, .inl rfl⟩) ha
    simp only [CoordInv, Bits32] at hI ⊢
    exact ⟨hI, z, rfl⟩
  case coord1 k =>
    obtain ⟨z, rfl⟩ := rdAny_bits (hrd ⟨k, .inr (.inl rfl)⟩) ha
    simp only [CoordInv, Bits32] at hI ⊢
    exact ⟨hI.1, hI.2, z, rfl⟩
  case coord2 k =>
    obtain ⟨z, rfl⟩ := rdAny_bits (hrd ⟨k, .inr (.inr (.inl rfl))⟩) ha
    simp only [CoordInv, Bits32] at hI ⊢
    exact ⟨hI.1, hI.2.1, hI.2.2, z, rfl⟩
  case coord3 k =>
    obtain ⟨z, rfl⟩ := rdAny_bits (hrd ⟨k, .inr (.inr (.inr rfl))⟩) ha
    simp only [CoordInv] at hI
    obtain ⟨hq, h0, h1, h2⟩ := hI
    have hnew : QuadBits { ac with w3 := .bits 32 z } := ⟨h0, h1, h2, z, rfl⟩
    by_cases hk : k.val = 0
    · simp only [CoordInv, afterQuad, afterCoord, hk, ↓reduceIte]
      exact fun _ => hnew
    · simp only [CoordInv, afterQuad, afterCoord, hk, ↓reduceIte]
      exact ⟨hq (by omega), hnew⟩
  case gather k =>
    simp only [CoordInv] at hI
    obtain rfl := (Option.some.inj (Option.some.inj ha)).symm
    simp only [CoordInv, afterGather]
    split_ifs
    · trivial
    · exact hI
    · exact fun _ => hI.2
  case elect =>
    apply coordInv_of_free
    rcases electNext_succ ha with rfl | ⟨s, rfl⟩
    · unfold leadNext afterTopk lensD
      split <;> (try split) <;> (try split) <;> exact trivial
    · exact trivial
  case loadTopk =>
    apply coordInv_of_free
    obtain ⟨x, rfl⟩ := ncWord_succ ha
    unfold afterTopk lensD
    split <;> exact trivial
  case loadExtra =>
    apply coordInv_of_free
    obtain ⟨x, rfl⟩ := ncWord_succ ha
    simp [Free, lensD]
  case qWait =>
    apply coordInv_of_free
    rcases poll_succ ha with rfl | rfl <;> simp [Free]
  case storeWait =>
    apply coordInv_of_free
    rcases poll_succ ha with rfl | rfl
    · simp [Free]
    · unfold loopEntry
      split <;> exact trivial
  case coordWait =>
    apply coordInv_of_free
    rcases poll_succ ha with rfl | rfl <;> simp [Free]
  case rawWait =>
    apply coordInv_of_free
    rcases poll_succ ha with rfl | rfl <;> simp [Free]
  case rawArrive =>
    apply coordInv_of_free
    obtain rfl := (Option.some.inj (Option.some.inj ha)).symm
    simp [Free]
  case coordFree =>
    apply coordInv_of_free
    obtain rfl := (Option.some.inj (Option.some.inj ha)).symm
    unfold loopEnd
    split <;> exact trivial
  case outBar =>
    apply coordInv_of_free
    obtain rfl := (Option.some.inj (Option.some.inj ha)).symm
    simp [Free]
  case exit => cases ha
  case leave => cases ha

/-- The elected lane's first state satisfies the invariant. -/
theorem coordInv_lead (d : D) : CoordInv (leadNext P L g d) := by
  apply coordInv_of_free
  unfold leadNext afterTopk lensD
  split <;> (try split) <;> (try split) <;> exact trivial

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The obligation of one site: the event is no fault. -/
abbrev NoUbAt (P : Params) (L : Launch) (g : Nat) (d : D) : Prop :=
  SiteFires P L g d (fun e => ∀ f, e.kind ≠ .ub f)

theorem noUb_elect (d : D) (hs : d.site = .elect) : NoUbAt P L g d := by
  tma_state d
  cases hs
  intro t ins e o hat _ hc hf
  have hm : t.regs Regs.reg_elect_7_val = some (w32 (i32 (-1))) :=
    registerFact hat.2.2.2.2
      (show Regs.reg_elect_7_val ∈ tmaLive Shard4.pc_elect_7 by decide +kernel)
  obtain ⟨_, _, rfl, _⟩ := V5.site_elect (bits := i32 (-1)) hc Shard4.code_elect_7
    (by simp only [readBits, readReg, hm]; rfl)
    (by
      rw [show (i32 (-1)).toNat = 4294967295 by decide]
      exact V5.Core.electMember_full (Nat.mod_lt (g % L.block) (by decide))) hf
  intro f h
  cases h

theorem noUb_lens (hp : Pre P L m) (d : D) (hok : SiteOk P L g d)
    (hs : d.site = .loadTopk ∨ d.site = .loadExtra) : NoUbAt P L g d := by
  intro t ins e o hat _ hc hf
  rcases hs with hs | hs
  · obtain ⟨x, hx⟩ := len_ptr (hok.1 hs)
    obtain ⟨bs, hk, -⟩ := topk_read hp hx hs hat hc hf
    rw [hk]
    intro f h
    cases h
  · obtain ⟨x, hx⟩ := len_ptr (hok.2.1 hs)
    obtain ⟨bs, hk, -⟩ := extra_read hp hx hs hat hc hf
    rw [hk]
    intro f h
    cases h

theorem noUb_qWait (hp : Pre P L m) (d : D) (hs : d.site = .qWait) : NoUbAt P L g d := by
  tma_state d
  cases hs
  tma_open
  exact poll_nonub (by rw [hpc]; decide) (rg 669) (rg 670)
    (al8 (m8_addi (m8_sbw hp) (by decide))) hf

theorem noUb_storeWait (hp : Pre P L m) (d : D) (hs : d.site = .storeWait) :
    NoUbAt P L g d := by
  tma_state d
  cases hs
  tma_open
  exact poll_nonub (by rw [hpc]; decide) (rg 672) (rg 670)
    (al8 (m8_addi (m8_sbw hp) (by decide))) hf

theorem noUb_coordWait (hp : Pre P L m) (d : D) (hs : d.site = .coordWait) :
    NoUbAt P L g d := by
  tma_state d
  cases hs
  tma_open
  exact poll_nonub (by rw [hpc]; decide) (rg 685) (rg 686)
    (al8 (m8_addi (m8_ringB hp _) (by decide))) hf

theorem noUb_rawWait (hp : Pre P L m) (d : D) (hs : d.site = .rawWait) : NoUbAt P L g d := by
  tma_state d
  cases hs
  tma_open
  exact poll_nonub (by rw [hpc]; decide) (rg 688) (rg 689)
    (al8 (m8_addi (m8_tileB hp _) (by decide))) hf

/-- **The coordinate quadruples' base plus a multiple of 16 is 16-byte aligned**, whatever the
ring slot. -/
theorem crd_al16 (hp : Pre P L m) (d : D) {off : Int} (h16 : off % 16 = 0) :
    (truncBits 32 (truncBits 32 (crdB L d) + BitVec.ofInt 64 off)).toNat % 16 = 0 := by
  have h2 := hp.sharedAlignment
  have h3 := hp.sharedBase
  have h4 := hp.sharedRange
  unfold sharedBytes at h4
  simp only [crdB, ringB, mad32, add32, shl, r32, i32, sbw, truncBits, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofInt, BitVec.toNat_shiftLeft]
  norm_num [Nat.shiftLeft_eq]
  omega

theorem noUb_coord (hp : Pre P L m) (d : D)
    (hs : ∃ k, d.site = .coord0 k ∨ d.site = .coord1 k ∨ d.site = .coord2 k ∨
      d.site = .coord3 k) : NoUbAt P L g d := by
  tma_state d
  obtain ⟨k, hs | hs | hs | hs⟩ := hs <;> cases hs <;> fin_cases k <;> tma_openS <;>
    change Fires _ (loadTmpl _ L g t .shared false _ _ _ _) e o at hf
  all_goals
    refine sharedLoad_noFault (rg 782) ?_ ?_ hf
    · decide
    · exact crd_al16 hp _ (by decide)

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- **A gather4 load is no fault** from the facts of its operands. -/
theorem gather_nonub_of (hp : Pre P L m) (hg : g < L.threads) {t : TState} {dst r1 r2 r3 r4 : Nat}
    {x : Nat} {y bw pw : BitVec 64} {c : Nat} {pc : Nat} {e : Event}
    {o : Option TState}
    (hf : Fires pc (eventTmpl Assumptions.all L g t
      (.cpTensor false false dst 0 (.reg 3049)
        [.reg 691, .reg r1, .reg r2, .reg r3, .reg r4] 696 0 none .fourRows
        (some (.reg 3050)))) e o)
    (hm : t.regs 3049 = some (.bits 64 (BitVec.ofNat 64 (P.param1Base + x))))
    (hx : x = 768 ∨ (x = 896 ∧ P.extra_topk ≠ 0))
    (h691 : t.regs 691 = some (.bits 32 0))
    (hrows : ∀ r, r ∈ [r1, r2, r3, r4] → ∃ z, t.regs r = some (.bits 32 z))
    (hdr : t.regs dst = some (.bits 32 y)) (hy : (truncBits 32 y).toNat = L.sharedBase + c)
    (hc : c % 128 = 0) (hb : t.regs 696 = some (.bits 32 bw))
    (hb8 : (truncBits 32 (truncBits 32 bw + BitVec.ofInt 64 0)).toNat % 8 = 0)
    (hpol : t.regs 3050 = some (.bits 64 pw)) : ∀ f, e.kind ≠ .ub f := by
  have h64 : (BitVec.ofNat 64 (P.param1Base + x)).toNat = P.param1Base + x := by
    have := hp.param1Range
    simp only [BitVec.toNat_ofNat]
    omega
  have hxr : x = 768 ∨ x = 896 := by omega
  have hal : (P.param1Base + x) % 64 = 0 := by
    have := hp.param1Align
    omega
  obtain ⟨d0, hbind, hval, hbox⟩ : ∃ d0 : TensorDescriptor.Descriptor 1,
      L.tensorMaps (P.param1Base + x) = some ⟨1, d0⟩ ∧ TensorDescriptor.Valid d0 ∧
        d0.box.size 1 = 1 := by
    rcases hx with rfl | ⟨rfl, hne⟩
    · exact ⟨_, hp.mapKVBind, Geometry.mapKv_valid_of_pre hp, by
        simp [mapKv, encodeKv]⟩
    · rcases hp.mapExtraKvBind with h0 | hb'
      · exact absurd h0 hne
      · exact ⟨_, hb', Geometry.mapExtraKv_valid_of_pre hp hne, by
          simp [mapExtraKv, encodeKv]⟩
  obtain ⟨z1, h1⟩ := hrows r1 (by simp)
  obtain ⟨z2, h2⟩ := hrows r2 (by simp)
  obtain ⟨z3, h3⟩ := hrows r3 (by simp)
  obtain ⟨z4, h4⟩ := hrows r4 (by simp)
  have hmap : tensorMap L g t (.reg 3049)
      [.reg 691, .reg r1, .reg r2, .reg r3, .reg r4] .fourRows =
      .ok (P.param1Base + x, ⟨1, d0⟩) := by
    unfold tensorMap
    simp only [bind, Except.bind, pure, Except.pure, tensorMapAddress_regBits hm, h64, hal,
      hbind, hval, hbox]
    simp [TensorMode.coordinates]
  have hvs : [Opnd.reg 691, .reg r1, .reg r2, .reg r3, .reg r4].mapM (readBits L g t 32) =
      .ok [truncBits 32 0, truncBits 32 z1, truncBits 32 z2, truncBits 32 z3,
        truncBits 32 z4] := by
    simp only [List.mapM_cons, List.mapM_nil, readBits32_reg h691, readBits32_reg h1,
      readBits32_reg h2, readBits32_reg h3, readBits32_reg h4, bind, Except.bind, pure,
      Except.pure]
  have hba : TensorDescriptor.BoxAligned (TensorMode.fourRows.transfer d0)
      (fun axis : Fin 2 => (BitVec.ofNat 32 ([truncBits 32 0, truncBits 32 z1, truncBits 32 z2,
        truncBits 32 z3, truncBits 32 z4].getD axis.val 0).toNat).toInt) := by
    simp [TensorDescriptor.BoxAligned, truncBits]
  have h128 : (truncBits 32 y).toNat % 128 = 0 := by
    have := hp.sharedAlignment
    have := hp.sharedBase
    omega
  have hcp := tensorLoadCopy_of (ca := false) (gt := false) (dst := dst) (off := 0) (mb := 696)
    (moff := 0) hmap (dst_loc hdr) h128
    (by simp only [Bool.false_eq_true, ↓reduceIte]; exact mbarLoc_word hb hb8) hvs hba
  exact tensor_nonub (pol_ok hpol) hcp (route_self hp (cta_lt hp hg)) hf

/-- **The coordinate registers of a gather's quadruple hold 32-bit words.** -/
theorem crd_bits (d : D) (k : Fin 16) (hs : d.site = .gather k) (hI : CoordInv d) {r : Nat}
    (hr : r ∈ ldRegs k.val) : ∃ z, valueOf P L g d r = .bits 32 z := by
  have hq : QuadBits d.cp ∧ QuadBits d.cq := by simpa only [CoordInv, hs] using hI
  obtain ⟨⟨a0, ha0⟩, ⟨a1, ha1⟩, ⟨a2, ha2⟩, ⟨a3, ha3⟩⟩ := hq.1
  obtain ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩, ⟨b2, hb2⟩, ⟨b3, hb3⟩⟩ := hq.2
  tma_state d
  simp only at hs
  subst hs
  dsimp only at ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
  fin_cases k <;> simp only [ldRegs, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
    rcases hr with rfl | rfl | rfl | rfl <;>
    simp [valueOf, values, dstVals, valuesLoop, valuesPre, valuesLaunch, crdWord, crdSlot,
      crdSrc, Quad.list, List.lookup, Regs.reg_elect_7_val, Regs.tmaIsMain, Regs.tmaParam1,
      Regs.param0Base, Regs.dequantParamBase, Regs.param1Base,
      ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]

set_option linter.unusedSimpArgs false in
/-- **A gather is no fault** in a loop state whose coordinate words are 32-bit words, whose block
is a main one or has the extra cache on. -/
theorem noUb_gather (hp : Pre P L m) (hg : g < L.threads) (d : D) (hs : ∃ k, d.site = .gather k)
    (hI : CoordInv d) {b : Nat} (hb : b < 2) (hbuf : d.buf = W b)
    (hmain : isMain d = true ∨ P.extra_topk ≠ 0) : NoUbAt P L g d := by
  obtain ⟨k, hs⟩ := hs
  have hq := fun {r : Nat} (hr : r ∈ ldRegs k.val) => crd_bits (P := P) (L := L) (g := g) d k hs
    hI hr
  have hx : (sel (isMain d) 768 896).toNat = 768 ∨
      ((sel (isMain d) 768 896).toNat = 896 ∧ P.extra_topk ≠ 0) := by
    cases hm : isMain d
    · rw [hm] at hmain
      exact .inr ⟨by simp [sel], hmain.resolve_left (by decide)⟩
    · exact .inl (by simp [sel])
  have hR : ∀ {n : Nat}, n ≤ 165632 →
      (truncBits 32 (addi (rawB L d) (n : Int))).toNat = L.sharedBase + (36864 * b + n) :=
    fun hn => rawDst hp hb hbuf hn
  tma_state d
  simp only at hs
  subst hs
  fin_cases k <;> tma_open <;>
  · have hreg := registerFact hF (r := 3049) (by decide)
    simp only [valueOf, values, dstVals, valuesLoop, valuesPre,
      List.lookup, List.cons_append, List.nil_append, Option.getD_some] at hreg
    refine gather_nonub_of hp hg hf hreg hx (registerFact hF (by decide)) ?_
      (registerFact hF (by decide)) (hR (by decide)) ?_ (registerFact hF (by decide))
      ?_ (registerFact hF (by decide))
    · intro r hr
      obtain ⟨z, hz⟩ := hq (r := r) (by simpa [ldRegs] using hr)
      refine ⟨z, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        rw [registerFact hF (by decide), hz]
    · interval_cases b <;> decide
    · exact al8 (m8_addi (m8_tileB hp _) (by decide))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Tma

end

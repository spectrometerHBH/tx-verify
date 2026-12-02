-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Regs

public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Static
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Index
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.ReturnV5
import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.Wg1V5
public import Lemmas.V5.Machine
public import Lemmas.V5.ThreadKit
import Lemmas.V5.Arith

section

public section
-- Merged from Machine.lean
/-! # Warpgroup 1's head and idle code as site machines

**The head** (pcs 1842–1849). The four warps of warpgroup 1 enter at `setmaxnreg.dec 72`
(`smr`), shuffle lane 0's warp index (`hsh`, pc 1843) and dispatch on the word (pcs
1844–1849): `4` to the MMA code, `5` to the TMA code, `7` to the index code, any other word to the
idle code. A control machine: it follows the code's dispatch on the word it receives. Its exits
are the sub-roles' first events: the MMA and TMA elections (pcs 1853 and 2165, after the masks'
moves, `mma`, `tma`) and the idle code's first event (`idle`), which depends on the launch
(`idleFirst`). On the word `7` the head walks the index warp's parameter prefix (pcs 2332–2359) to
its first event (`index`, at `ixFirst`, with the index role's control table `ixFacts`).

**The idle code** (pcs 2587–2605, warp 6 and the lanes of warps 4 and 5 that lose their
election). A CTA beyond the batch returns (`ret`); else the code loads the row's top-k length when
its pointer is set (`ldA`, pc 2596) and the extra length when that pointer is set (`ldB`, pc
2601), meets the other roles at named barrier 12 (`bar`, pc 2604) and returns. The loads' values
are not used. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

/-! ### The idle code -/

section
variable (P : Params) (L : Launch) (g : Nat)

/-- The idle site's successor under the launch's optional extra length. -/
@[expose]
def isucc (s : IdleSite) (e : Event) : Option (Option IdleSite) :=
  idleNext (idleAfterA P) s e

end

/-! ### The head -/

inductive Site where
  | smr | hsh | mma | tma | index | idle
  deriving DecidableEq

/-- The sub-roles the head's exits pass to. -/
inductive Exit where
  | mma | tma | index | idle
  deriving DecidableEq

section
variable (P : Params) (L : Launch) (g : Nat)

@[expose]
def Site.pc : Site → Nat
  | .smr => 1842 | .hsh => 1843 | .mma => 1853 | .tma => 2165
  | .index => (ixFirst P L g).1.pc
  | .idle => (idleFirst P L g).pc

/-- The head carries the launch coordinates, lane and thread identifiers, and parameter bases.
The shuffle reads the warp identifier before dispatch. -/
abbrev headRegs : List Nat := [459, 460, 461, Regs.reg_shfl_2_src0, 466, 2990, 2991]

/-- Registers handed to the MMA election after its mask and zero are prepared. -/
abbrev mmaEntryRegs : List Nat := [459, 460, 793, Regs.reg_elect_6_src0, 2990, 2991]

/-- Registers handed to the TMA election after its mask and zero are prepared. -/
abbrev tmaEntryRegs : List Nat := [460, 662, Regs.reg_elect_7_src0, 2990, 2991]

/-- The index and idle exits use their role's entry facts. The other sites use the entry
registers named by their live sets. -/
abbrev headFacts : Site → List (Nat × Value)
  | .index => ixFacts P L g (ixFirst P L g).2 (ixFirst P L g).1
  | .smr => factsFrom headRegs (entryVal L g)
  | .hsh => factsFrom headRegs (entryVal L g)
  | .mma => factsFrom mmaEntryRegs (entryVal L g)
  | .tma => factsFrom tmaEntryRegs (entryVal L g)
  | .idle => idleEnd P L g (idleFirst P L g)

/-- The dispatch on the shuffled word (pcs 1844–1849). -/
@[expose]
def dispatch (v : Value) : Option (Option Site) :=
  match v with
  | .bits 32 x =>
    if scmpi .eq .b x 7 then some (some .index)
    else if scmpi .eq .b x 5 then some (some .tma)
    else if scmpi .ne .b x 4 then some (some .idle) else some (some .mma)
  | _ => some none

/-- The successor after event `e`; the exits have none (the sub-roles follow them). -/
@[expose]
def succ (s : Site) (e : Event) : Option (Option Site) :=
  match s with
  | .smr => some (some .hsh)
  | .hsh =>
    match e.kind with
    | .shfl _ _ _ _ v _ => dispatch v
    | _ => none
  | _ => none

/-- The exits. -/
@[expose]
def exitOf : Site → Option Exit
  | .mma => some .mma
  | .tma => some .tma
  | .index => some .index
  | .idle => some .idle
  | _ => none

end

/-- The head checks the source of its shuffle and the registers needed by each handoff. -/
@[expose, reducible]
def headSiteMachine (mode : V5.SafetyMode) (P : Params) (L : Launch) (g : Nat) :
    V5.SiteMachine mode kernel Assumptions.all L g where
  D := Site
  init := .smr
  pc := Site.pc P L g
  AtD s t := t.pc = s.pc P L g ∧ t.sub = 0 ∧ t.acc = [] ∧
    t.fault = none ∧ Holds t.regs (headFacts P L g s)
  atD_pc := fun h => h.1
  atD_fault := fun h => h.2.2.2.1
  guardOk_sound := by intro d t gd _ h; cases h; rfl
  inv := fun _ => True
  next := succ

/-- The idle sites use their length or closing-barrier facts. -/
@[expose, reducible]
def idleSite (P : Params) (L : Launch) (g : Nat) :
    V5.SiteMachine .deferred kernel Assumptions.all L g where
  D := IdleSite
  init := idleFirst P L g
  pc := IdleSite.pc
  AtD d t := t.pc = d.pc ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧
    Holds t.regs (idleEnd P L g d)
  atD_pc h := h.1
  atD_fault h := h.2.2.2.1
  guardOk d := V5.Cert.SiteGuardTrue (idleEnd P L g d)
  guardOk_sound ha hg := V5.guardHolds_of_facts ha.2.2.2.2 hg
  inv _ := True
  next := isucc P

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
end

public section
-- Merged from Shape.lean
/-! # Warpgroup 1's head and idle code: their events by state

The head's `setmaxnreg` releases registers down to 72; its shuffle sends the warp index as the
code computes it (`%tid.x >> 5`) from lane 0; the exits fire their sub-roles' events. The idle
code's two loads are `.nc` loads (or undefined behaviour), its barrier is named barrier 12 over
384 threads (the CTA, so the event names no count), its last event the return. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false

/-- The event-shape table of the head. -/
@[expose]
def Ev (L : Launch) (g : Nat) (s : Site) (e : Event) : Prop :=
  match s with
  | .smr => ∃ inst, e.kind = .setMaxReg false 72 inst
  | .hsh => ∃ r ok, e.kind = .shfl .idx (w32 (shru (tw L g) 5)) 0 31 r ok
  | _ => True

/-- The event-shape table of the idle code. -/
@[expose]
def IEv (s : IdleSite) (e : Event) : Prop :=
  match s with
  | .ldA | .ldB => (∃ a bs, e.kind = .nc a bs) ∨ ∃ f, e.kind = .ub f
  | .bar => e.kind = .bar 12 none .sync
  | .ret => e.kind = .exit

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- Evaluate the certified head shuffle in a state satisfying its entry facts. -/
theorem headShuffle (hp : Pre P L m) {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hat : (headSiteMachine .deferred P L g).AtD .hsh t)
    (hc : kernel.code[1843]? = some ins)
    (hf : Fires 1843 (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ recv ok, e = ⟨1843, .shfl .idx (w32 (shru (tw L g) 5)) 0 31 recv ok⟩ ∧
      o = some (PTX.next (setReg (setReg t Regs.reg_shfl_2_dst0 recv)
        Regs.reg_shfl_2_dst1 (.pred ok))) := by
  have hr : t.regs Regs.reg_shfl_2_val = some (w32 (shru (tw L g) 5)) :=
    holds_mem hat.2.2.2.2 (mem_factsFrom (by decide +kernel))
  exact Wg1V5.shuffle hp.block hc hr hf

/-- **The event a state of the head fires is the event of its site.** -/
theorem shape (hp : Pre P L m) :
    ∀ {s t ins e o}, (headSiteMachine .deferred P L g).AtD s t →
      (headSiteMachine .deferred P L g).inv s → kernel.code[s.pc P L g]? = some ins →
      Fires (s.pc P L g) (eventTmpl Assumptions.all L g t ins.op) e o → Ev L g s e := by
  intro s t ins e o hat _ hc hf
  cases s
  case smr =>
    obtain ⟨i, he, _⟩ := Wg1V5.release hc hf
    exact ⟨i, congrArg Event.kind he⟩
  case hsh =>
    obtain ⟨r, ok, he, _⟩ := headShuffle hp hat hc hf
    exact ⟨r, ok, congrArg Event.kind he⟩
  all_goals trivial

/-- The idle barrier emits one CTA-wide synchronization and advances the lane. -/
theorem idleBarFires (hp : Pre P L m) {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hat : (idleSite P L g).AtD .bar t)
    (hc : kernel.code[2604]? = some ins)
    (hf : Fires 2604 (eventTmpl Assumptions.all L g t ins.op) e o) :
    e = ⟨2604, .bar 12 none .sync⟩ ∧ o = some (PTX.next t) := by
  have hid : t.regs Regs.reg_bar_14_src0 = some (w32 (i32 12)) :=
    holds_mem hat.2.2.2.2 (mem_factsFrom (by decide +kernel))
  have hn : t.regs Regs.reg_bar_14_src1 = some (w32 (i32 384)) :=
    holds_mem hat.2.2.2.2 (mem_factsFrom (by decide +kernel))
  exact Wg1V5.idleBar hp.block hc hid hn hf

/-- **The event a state of the idle code fires is the event of its site.** -/
theorem ishape (hp : Pre P L m) :
    ∀ {s t ins e o}, (idleSite P L g).AtD s t → (idleSite P L g).inv s →
      kernel.code[s.pc]? = some ins →
      Fires s.pc (eventTmpl Assumptions.all L g t ins.op) e o → IEv s e := by
  intro s t ins e o hat _ hc hf
  cases s with
  | ldA =>
    rw [Wg1V5.topkLengthTmpl hc] at hf
    exact Wg1V5.lengthShape hf
  | ldB =>
    rw [Wg1V5.extraLengthTmpl hc] at hf
    exact Wg1V5.lengthShape hf
  | bar => exact congrArg Event.kind (idleBarFires hp hat hc hf).1
  | ret => exact congrArg Event.kind (ReturnV5.fired rfl hc hf).1

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
end

public section
-- Merged from Ref.lean
/-! # Warpgroup 1's head: its reference invariant

`HRef L g s sh`: at head site `s`, with `sh` shuffles among the thread's events before it. Before
the head's shuffle the thread made the startup's two and is in warpgroup 1; after it, three, and
the exit is the launch's warp's: warp 4 at the MMA exit, warp 5 at the TMA exit, warp 4, 5 or 6 at
the idle exit, warp 7 at the index exit (the dispatch's word is the launch's warp word, which
the following premise owes, `Common/Recv.lean`). These are the facts the sub-entries' gates
(`subSel`) read. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
open PTX

/-- **The head's reference invariant.** -/
@[expose]
def HRef (L : Launch) (g : Nat) (s : Site) (sh : Nat) : Prop :=
  match s with
  | .smr | .hsh => sh = 2 ∧ wgOf L g = 1
  | .mma => 3 ≤ sh ∧ warpOf L g = 4
  | .tma => 3 ≤ sh ∧ warpOf L g = 5
  | .index => 3 ≤ sh ∧ warpOf L g = 7
  | .idle => 3 ≤ sh ∧ 4 ≤ warpOf L g ∧ warpOf L g < 7

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
end

public section
-- Merged from Time.lean
/-! # Warpgroup 1's local times

The head's sites in order (`time`: the `setmaxnreg` `0`, the shuffle `1`, an exit `2`) and the
idle code's (`itime`: the two length loads `0` and `1`, named barrier 12 `2`, the return `3`).
The glued table (`Common/Time.lean`) places them after the startup: the head at `headBase`, the
idle code at `idleBase`. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1

/-- **The head's local time.** -/
@[expose]
def time : Site → Nat
  | .smr => 0
  | .hsh => 1
  | _ => 2

/-- **The idle code's local time.** -/
@[expose]
def itime : IdleSite → Nat
  | .ldA => 0
  | .ldB => 1
  | .bar => 2
  | .ret => 3

theorem time_le (s : Site) : time s ≤ 2 := by cases s <;> decide

theorem itime_le (s : IdleSite) : itime s ≤ 3 := by cases s <;> decide

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
end

public section

/-! # The head's reference invariant is kept by every step

`hrefNext`: from a head state with `HRef` (with `sh` shuffles before it), an event of its shape
leads to a state with `HRef` at the shuffle count bumped by the event. The shuffle's word is a
premise (`hrecv`): lane 0 of the warp sent the launch's warp word (`warpW`), the head's shuffle
being the warp's third, the instance after the startup's two (`Common/Recv.lean`'s argument with
the head's state at the source). With it the dispatch goes to the launch's warp's exit: in
warpgroup 1 (warps 4 to 7) the word `4` to the MMA exit, `5` to the TMA exit, `6` to the idle
exit, `7` to the index exit. The idle code has no invariant. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- **The head's invariant is kept by every head step.** -/
theorem hrefNext (hp : Pre P L m) {s s' : Site} {e : Event} {sh : Nat} (hR : HRef L g s sh)
    (hev : Ev L g s e) (hs : succ s e = some (some s'))
    (hrecv : ∀ a r ok, e.kind = .shfl .idx a 0 31 r ok → r = w32 (warpW L g)) :
    HRef L g s' (sh + if Execution.isShfl e then 1 else 0) := by
  obtain ⟨pc, kd⟩ := e
  cases s with
  | smr =>
    obtain ⟨inst, hk⟩ := hev
    simp only at hk
    subst hk
    simp only [succ, Option.some.injEq] at hs
    subst hs
    obtain ⟨h2, hw⟩ := hR
    simp [HRef, Execution.isShfl, h2, hw]
  | hsh =>
    obtain ⟨r, ok, hk⟩ := hev
    simp only at hk
    subst hk
    obtain ⟨h2, hw⟩ := hR
    have hr := hrecv _ r ok rfl
    subst hr
    have hlt : warpOf L g < 2 ^ 32 := by have := warpOf_lt (g := g) hp; omega
    have h4 : 4 ≤ warpOf L g ∧ warpOf L g < 8 := by
      simp only [wgOf, warpOf] at hw ⊢
      omega
    have hword := V5.Arith.trunc32_ofNat_lt hlt
    have wordNat : (truncBits 32 (warpW L g)).toNat = warpOf L g := by
      rw [show warpW L g = BitVec.ofNat 64 (warpOf L g) from rfl, hword]
      exact V5.Arith.toNat_ofNat_of_lt (by omega)
    have e7 : scmpi .eq .b (warpW L g) 7 = decide (warpOf L g = 7) := by
      rw [scmpi, V5.Arith.compare_b, wordNat]
      rfl
    have e5 : scmpi .eq .b (warpW L g) 5 = decide (warpOf L g = 5) := by
      rw [scmpi, V5.Arith.compare_b, wordNat]
      rfl
    have e4 : scmpi .ne .b (warpW L g) 4 = decide (warpOf L g ≠ 4) := by
      rw [scmpi, V5.Arith.compare_b, wordNat]
      rfl
    simp only [succ, dispatch, e7, e5, e4, decide_eq_true_eq] at hs
    simp only [Execution.isShfl, ↓reduceIte, h2]
    split_ifs at hs with h7 h5 h4' <;> simp only [Option.some.injEq] at hs <;>
      subst hs <;> simp only [HRef] <;> omega
  | _ => simp [succ] at hs

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
end

public section
/-! # Warpgroup 1's termination measures

The local times give the head and idle site order. Every transition raises them (`measure_step`,
`imeasure_step`), so a lane makes at most two head events and four idle events. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
open PTX

/-- **The head's measure.** -/
@[expose]
def measure (s : Site) : Nat := time s

/-- **The idle code's measure.** -/
@[expose]
def imeasure (s : IdleSite) : Nat := itime s

/-- **Every head transition raises the measure.** -/
theorem measure_step {s s' : Site} {e : Event} (h : succ s e = some (some s')) :
    measure s < measure s' := by
  cases s with
  | smr =>
    simp only [succ, Option.some.injEq] at h
    subst h
    decide
  | hsh =>
    simp only [succ] at h
    split at h
    · simp only [dispatch] at h
      split at h
      · split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;>
          decide
      · cases h
    · cases h
  | _ => simp [succ] at h

/-- **Every idle transition raises the measure.** -/
theorem imeasure_step {P : Params} {s s' : IdleSite} {e : Event}
    (h : isucc P s e = some (some s')) : imeasure s < imeasure s' := by
  cases s with
  | ldA =>
    simp only [isucc, idleNext, afterNc] at h
    split at h
    · split at h
      · simp only [Option.some.injEq] at h
        subst h
        simp only [imeasure, idleAfterA]
        split <;> decide
      · cases h
    · cases h
  | ldB =>
    simp only [isucc, idleNext, afterNc] at h
    split at h
    · split at h
      · simp only [Option.some.injEq] at h
        subst h
        decide
      · cases h
    · cases h
  | bar =>
    simp only [isucc, idleNext, Option.some.injEq] at h
    subst h
    decide
  | ret => simp [isucc, idleNext] at h

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
end

end

section

public section
-- Merged from NcRead.lean
/-! # The idle code's length loads read the row's words

-- domain: consistent

The event the idle code fires at a length load whose pointer is set (`ldA`, pc 2596; `ldB`, pc
2601) is the `.nc` read of the four bytes of the row's word (`idle_topk_read`, `idle_extra_read`):
the address register holds the row's address in the array (`idleVal`, `Lib/Idle.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}
  {s : IdleSite} {t : TState} {ins : Instr} {e : Event} {o : Option TState}

/-- **The top-k length load reads the row's word.** -/
theorem idle_topk_read (hp : Pre P L m) {x : Nat} (hx : P.topkLenBase = some x)
    (hs : s = .ldA) (hat : (idleSite P L g).AtD s t)
    (hc : kernel.code[(idleSite P L g).pc s]? = some ins)
    (hf : Fires ((idleSite P L g).pc s) (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ bs, ReadsLaunchWord e (x + 4 * ctaidY L g) bs := by
  obtain ⟨-, hal, hrange⟩ := hp.topkLenAddressable x hx
  obtain ⟨hpc, hsub, -, -, hF⟩ := hat
  subst hs
  have hreg := holds_mem hF (mem_factsFrom (r := Regs.reg_load_41_addr) (by decide +kernel))
  simp only [idleVal, idleVals, hx, Option.getD_some, List.lookup] at hreg
  rw [Wg1V5.topkLengthTmpl hc] at hf
  exact len_read hp hrange hal hpc hsub hreg
    (by show ncLoads.contains 2596 = true; decide) hf

/-- **The extra length load reads the row's word.** -/
theorem idle_extra_read (hp : Pre P L m) {x : Nat} (hx : P.extraTopkLenBase = some x)
    (hs : s = .ldB) (hat : (idleSite P L g).AtD s t)
    (hc : kernel.code[(idleSite P L g).pc s]? = some ins)
    (hf : Fires ((idleSite P L g).pc s) (eventTmpl Assumptions.all L g t ins.op) e o) :
    ∃ bs, ReadsLaunchWord e (x + 4 * ctaidY L g) bs := by
  obtain ⟨-, hal, hrange⟩ := hp.extraTopkLenAddressable x hx
  obtain ⟨hpc, hsub, -, -, hF⟩ := hat
  subst hs
  have hreg := holds_mem hF (mem_factsFrom (r := Regs.reg_load_42_addr) (by decide +kernel))
  simp only [idleVal, idleVals, hx, Option.getD_some, List.lookup] at hreg
  rw [Wg1V5.extraLengthTmpl hc] at hf
  exact len_read hp hrange hal hpc hsub hreg
    (by show ncLoads.contains 2601 = true; decide) hf

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
end

public section
-- Merged from Steps.lean
/-! # Warpgroup 1's head and idle code: their obligations

The head's `setmaxnreg` steps to the shuffle; the shuffle's successor is the code's dispatch on
its word: the TMA or MMA election, the idle code's first event (`idleFirst`, by its cases), or
the index warp's first event (`ixFirst`, by its parameter prefix `ixw_entry`). The idle code's
loads continue by the extra pointer's test, its barrier to the return. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- The facts after the head shuffle returned the word `x` with validity `ok`. -/
abbrev hshFacts (L : Launch) (g : Nat) (x : BitVec 64) (ok : Bool) : List (Nat × Value) :=
  (Regs.reg_shfl_2_dst1, .pred ok) :: (Regs.reg_shfl_2_dst0, .bits 32 x) ::
    factsFrom headRegs (entryVal L g)

private theorem entryReg {t : TState} {x : BitVec 64} {ok : Bool} {r : Nat}
    (ht : At t 1844 (hshFacts L g x ok)) (hr : r ∈ headRegs) :
    t.regs r = some (entryVal L g r) :=
  holds_mem ht.2.2.2.2.2.2 (mem_factsFrom hr)

theorem head_tma (x : BitVec 64) (ok : Bool) (h7 : ¬ scmpi .eq .b x 7 = true)
    (h5 : scmpi .eq .b x 5 = true) {t : TState}
    (ht : At t 1844 (hshFacts L g x ok)) :
    ∃ u, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t u ∧
      At u 2165 (factsFrom tmaEntryRegs (entryVal L g)) := by
  obtain ⟨u, hr, hpc, hs, ha, hf, hzero, hmask, hframe⟩ :=
    Wg1V5.tmaEntry (L := L) (g := g) ht.1 ht.2.2.2.1 ht.2.2.2.2.2.1
      (Bool.eq_false_iff.mpr h7) h5
  refine ⟨u, V5.Core.run_rtg hr, hpc, hs, ha, hf, holds_of_pointwise ?_⟩
  intro r hmem
  change r ∈ [460, 662, 663, 2990, 2991] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact hzero
    | exact hmask
    | exact (hframe _ (by decide)).trans (entryReg ht (by decide +kernel))

theorem head_mma (x : BitVec 64) (ok : Bool) (h7 : ¬ scmpi .eq .b x 7 = true)
    (h5 : ¬ scmpi .eq .b x 5 = true) (h4 : ¬ scmpi .ne .b x 4 = true) {t : TState}
    (ht : At t 1844 (hshFacts L g x ok)) :
    ∃ u, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t u ∧
      At u 1853 (factsFrom mmaEntryRegs (entryVal L g)) := by
  obtain ⟨u, hr, hpc, hs, ha, hf, hzero, hmask, hframe⟩ :=
    Wg1V5.mmaEntry (L := L) (g := g) ht.1 ht.2.2.2.1 ht.2.2.2.2.2.1
      (Bool.eq_false_iff.mpr h7) (Bool.eq_false_iff.mpr h5) (Bool.eq_false_iff.mpr h4)
  refine ⟨u, V5.Core.run_rtg hr, hpc, hs, ha, hf, holds_of_pointwise ?_⟩
  intro r hmem
  change r ∈ [459, 460, 793, 794, 2990, 2991] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact hzero
    | exact hmask
    | exact (hframe _ (by decide)).trans (entryReg ht (by decide +kernel))

/-- The head's dispatch reaches the idle code's entry, followed by its parameter walk. -/
theorem head_idle (hp : Pre P L m) (x : BitVec 64) (ok : Bool)
    (h7 : ¬ scmpi .eq .b x 7 = true) (h5 : ¬ scmpi .eq .b x 5 = true)
    (h4 : scmpi .ne .b x 4 = true) {t : TState}
    (ht : At t 1844 (hshFacts L g x ok)) :
    ∃ u, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t u ∧
      At u (idleFirst P L g).pc (idleEnd P L g (idleFirst P L g)) := by
  obtain ⟨v, hr, hpc, hs, ha, hf, hframe⟩ :=
    Wg1V5.idleEntry (L := L) (g := g) ht.1 ht.2.2.2.1 ht.2.2.2.2.2.1
      (Bool.eq_false_iff.mpr h7) (Bool.eq_false_iff.mpr h5) h4
  obtain ⟨n, walk⟩ := IdleWalk.walk (g := g) hp
  obtain ⟨u, huv, hAt⟩ := walk v ⟨hpc, hs, ha, hf,
    (hframe 460 (by decide)).trans (entryReg ht (by decide +kernel)),
    (hframe 2991 (by decide)).trans (entryReg ht (by decide +kernel)), trivial⟩
  exact ⟨u, (V5.Core.run_rtg hr).trans (V5.Core.run_rtg huv), hAt⟩

/-- The head's dispatch on word 7 reaches the index code's entry. -/
theorem head_index_entry (x : BitVec 64) (ok : Bool) (h7 : scmpi .eq .b x 7 = true)
    {t : TState} (ht : At t 1844 (hshFacts L g x ok)) :
    ∃ u, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t u ∧
      At u 2332 (factsFrom ixEntryRegs (entryVal L g)) := by
  obtain ⟨u, hr, hpc, hs, ha, hf, hframe⟩ :=
    Wg1V5.indexEntry (L := L) (g := g) ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1
      ht.2.2.2.2.2.1 h7
  refine ⟨u, V5.Core.run_rtg hr, hpc, hs, ha, hf, holds_of_pointwise ?_⟩
  intro r hmem
  change r ∈ [459, 460, 461, 466, 2991] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  all_goals exact (hframe _ (by decide)).trans (entryReg ht (by decide +kernel))

/-- The index dispatch continues with the index warp's parameter prefix. -/
theorem head_index (hp : Pre P L m) (x : BitVec 64) (ok : Bool)
    (h7 : scmpi .eq .b x 7 = true) {t : TState} (ht : At t 1844 (hshFacts L g x ok)) :
    ∃ u, Relation.ReflTransGen (Tau kernel Assumptions.all L g) t u ∧
      (headSiteMachine .deferred P L g).Good (some .index) u := by
  obtain ⟨v, htv, hv⟩ := head_index_entry x ok h7 ht
  rcases ixw_entry hp v hv with ⟨u, hr, hu⟩ | ⟨u, f, hr, hf⟩
  · exact ⟨u, htv.trans hr, .inl ⟨hu, trivial⟩⟩
  · exact ⟨u, htv.trans hr, .inr ⟨f, hf⟩⟩

/-- The head's sites but the shuffle: the `setmaxnreg` steps to the shuffle. -/
theorem headReleaseStep (s : Site) (hx : exitOf s = none) (hh : s ≠ .hsh) :
    (headSiteMachine .inline P L g).StepAt s := by
  cases s <;> try (simp [exitOf] at hx)
  case hsh => exact (hh rfl).elim
  case smr =>
    refine ⟨?_, ?_⟩
    · intro _
      obtain ⟨ins, hc, hl, hg⟩ := Wg1V5.releaseSite
      exact ⟨ins, hc, hl, hg⟩
    · intro t e u ins hat _ hc hf
      obtain ⟨_, _, hu⟩ := Wg1V5.release hc hf
      cases hu
      obtain ⟨hpc, hs, ha, hf, hr⟩ := hat
      refine .inl (.inr ⟨.hsh, PTX.next t, rfl, .refl, ?_, trivial⟩)
      exact ⟨by simp only [PTX.next, hpc]; rfl, hs, ha, hf, hr⟩

/-- The dispatch never stops on a received word. -/
theorem dispatch_ne (v : Value) : dispatch v ≠ none := by
  simp only [dispatch]
  split
  · split_ifs <;> simp
  · simp

private theorem shuffleAt {t : TState} (hat : (headSiteMachine .deferred P L g).AtD .hsh t)
    (recv : Value) (ok : Bool) :
    At (PTX.next (setReg (setReg t Regs.reg_shfl_2_dst0 recv) Regs.reg_shfl_2_dst1 (.pred ok)))
      1844 ((Regs.reg_shfl_2_dst1, .pred ok) :: (Regs.reg_shfl_2_dst0, recv) ::
        headFacts P L g .hsh) := by
  exact (certWritePair hat (by
    simp only [headFacts, factsFrom_keys]
    decide +kernel))

/-- The certified head shuffle continues along the dispatch path for the received word. -/
private theorem headShuffleStep (hp : Pre P L m) :
    (headSiteMachine .deferred P L g).StepAt .hsh := by
  refine ⟨?_, ?_⟩
  · intro _
    obtain ⟨ins, hc, hl, hg⟩ := Wg1V5.shuffleSite
    exact ⟨ins, hc, hl, hg⟩
  · intro t e u ins hat _ hc hf
    obtain ⟨recv, ok, rfl, hu⟩ := headShuffle hp hat hc hf
    cases hu
    have hat' := shuffleAt (P := P) hat recv ok
    change (dispatch recv = some none ∨
      ∃ d' t', dispatch recv = some (some d') ∧ Relation.ReflTransGen
        (Tau kernel Assumptions.all L g) _ t' ∧
        (headSiteMachine .deferred P L g).Good (some d') t') ∨
      (dispatch recv = none ∧
        V5.Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) _)
    unfold dispatch
    split
    · rename_i x
      split_ifs with h7 h5 h4
      · obtain ⟨v, hr, hv⟩ := head_index hp x ok h7 hat'
        exact .inl (.inr ⟨.index, v, rfl, hr, hv⟩)
      · obtain ⟨v, hr, hv⟩ := head_tma x ok h7 h5 hat'
        exact .inl (.inr ⟨.tma, v, rfl, hr, .inl ⟨hv, trivial⟩⟩)
      · obtain ⟨v, hr, hv⟩ := head_idle hp x ok h7 h5 h4 hat'
        exact .inl (.inr ⟨.idle, v, rfl, hr, .inl ⟨hv, trivial⟩⟩)
      · obtain ⟨v, hr, hv⟩ := head_mma x ok h7 h5 h4 hat'
        exact .inl (.inr ⟨.mma, v, rfl, hr, .inl ⟨hv, trivial⟩⟩)
    · exact .inl (.inl rfl)

/-- The head releases registers, then dispatches on the received warp index. -/
theorem headSiteStep (hp : Pre P L m) (s : Site) (hx : exitOf s = none) :
    (headSiteMachine .deferred P L g).StepAt s := by
  by_cases hh : s = .hsh
  · subst hh
    exact headShuffleStep hp
  · exact (headReleaseStep s hx hh).toDeferred

private abbrev idleV5 (mode : V5.SafetyMode) (P : Params) (L : Launch) (g : Nat) :=
  Wg1V5.idleMachine mode L g (idleFirst P L g) (pw8 (P.topkLenBase.getD 0))
    (pw8 (P.extraTopkLenBase.getD 0)) (r2W L g)

private theorem idleAt_iff (mode : V5.SafetyMode) (s : IdleSite) (t : TState) :
    (idleSite P L g).AtD s t ↔ (idleV5 mode P L g).AtD s t := by
  cases s with
  | ldA =>
    constructor
    · rintro ⟨hpc, hs, ha, hf, hrow, hptr, haddr, -⟩
      exact ⟨hpc, hs, ha, hf, hrow, hptr, haddr⟩
    · rintro ⟨hpc, hs, ha, hf, hrow, hptr, haddr⟩
      exact ⟨hpc, hs, ha, hf, hrow, hptr, haddr, trivial⟩
  | ldB =>
    constructor
    · rintro ⟨hpc, hs, ha, hf, haddr, -⟩
      exact ⟨hpc, hs, ha, hf, haddr⟩
    · rintro ⟨hpc, hs, ha, hf, haddr⟩
      exact ⟨hpc, hs, ha, hf, haddr, trivial⟩
  | bar =>
    constructor
    · rintro ⟨hpc, hs, ha, hf, hid, hnum, -⟩
      exact ⟨hpc, hs, ha, hf, hid, hnum⟩
    · rintro ⟨hpc, hs, ha, hf, hid, hnum⟩
      exact ⟨hpc, hs, ha, hf, hid, hnum, trivial⟩
  | ret => rfl

/-- The strict idle step used by the no-UB proof. -/
theorem stepAt_idle (hp : Pre P L m) (s : IdleSite) : (idleSite P L g).toInline.StepAt s := by
  have h : (idleV5 .inline P L g).StepAt s := Wg1V5.idleStep .inline hp.block s
  refine ⟨?_, ?_⟩
  · intro hi
    obtain ⟨ins, hc, hl, hg⟩ := h.site hi
    exact ⟨ins, hc, hl, hg ▸ trivial⟩
  · intro t e u ins hat hi hc hf
    rcases h.step ins ((idleAt_iff .inline s t).mp hat) hi hc hf with
      (hn | ⟨s', v, hn, hr, hgood⟩) | hd
    · exact .inl (.inl hn)
    · exact .inl (.inr ⟨s', v, hn, hr, (idleAt_iff .inline s' v).mpr hgood.1, hgood.2⟩)
    · exact .inr hd

/-- The idle role's deferred step used by the followed execution. -/
theorem stepAt_idleSite (hp : Pre P L m) (s : IdleSite) : (idleSite P L g).StepAt s := by
  have h : (idleV5 .deferred P L g).StepAt s := Wg1V5.idleStep .deferred hp.block s
  refine ⟨?_, ?_⟩
  · intro hi
    obtain ⟨ins, hc, hl, hg⟩ := h.site hi
    exact ⟨ins, hc, hl, hg ▸ trivial⟩
  · intro t e u ins hat hi hc hf
    rcases h.step ins ((idleAt_iff .deferred s t).mp hat) hi hc hf with
      (hn | ⟨s', v, hn, hr, hgood⟩) | hd
    · exact .inl (.inl hn)
    · refine .inl (.inr ⟨s', v, hn, hr, ?_⟩)
      rcases hgood with ⟨hat', hi'⟩ | hub
      · exact .inl ⟨(idleAt_iff .deferred s' v).mpr hat', hi'⟩
      · exact .inr hub
    · exact .inr hd

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
end

public section
-- Merged from StepFor.lean
/-! # The head's shuffle is strict for the words that are not the index warp's

`Wg1.stepFor_hsh`: the strict step of the head's shuffle for an event whose
received word is not `7`. The words `4`, `5` and the idle code's reach their site by a strict
segment (`head_mma`, `head_tma`, `head_idle`); only the word `7`'s walk (`head_index`) is
tolerant. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
open PTX PTX.Proof
open PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Word

noncomputable section
set_option maxRecDepth 100000

variable {P : Params} {L : Launch} {m : Mem0} {g : Nat}

/-- **The head's shuffle, strict for an event that received a word other than `7`.** -/
theorem stepFor_hsh (hp : Pre P L m) (e : Event)
    (h7 : ∀ md av bv cv x ok, e = ⟨Site.pc P L g .hsh, .shfl md av bv cv (.bits 32 x) ok⟩ →
      ¬ scmpi .eq .b x 7 = true) : (headSiteMachine .deferred P L g).StepFor .hsh e := by
  intro t u ins hat _ hc hf
  obtain ⟨recv, ok, rfl, hu⟩ := headShuffle hp hat hc hf
  cases hu
  have hat' := shuffleAt (P := P) hat recv ok
  cases recv <;> try exact .inl (.inl rfl)
  case bits w x =>
    by_cases hw : w = 32
    · subst w
      have h7x := h7 .idx (w32 (shru (tw L g) 5)) 0 31 x ok rfl
      by_cases h5 : scmpi .eq .b x 5 = true
      · obtain ⟨v, hr, hv⟩ := head_tma x ok h7x h5 hat'
        exact .inl (.inr ⟨.tma, v, by simp [headSiteMachine, succ, dispatch, h7x, h5],
          hr, hv, trivial⟩)
      by_cases h4 : scmpi .ne .b x 4 = true
      · obtain ⟨v, hr, hv⟩ := head_idle hp x ok h7x h5 h4 hat'
        exact .inl (.inr ⟨.idle, v, by simp [headSiteMachine, succ, dispatch, h7x, h5, h4],
          hr, hv, trivial⟩)
      · obtain ⟨v, hr, hv⟩ := head_mma x ok h7x h5 h4 hat'
        exact .inl (.inr ⟨.mma, v, by simp [headSiteMachine, succ, dispatch, h7x, h5, h4],
          hr, hv, trivial⟩)
    · exact .inl (.inl (by simp [headSiteMachine, succ, dispatch, hw]))

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
end

end

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Idle
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.IndexVal
public import Kernels.FlashMlaSparseDecodeH64.Proof.Ref.Sites
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Lemmas.Flow.Code
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.ParamSteps
public import Lemmas.Flow.Step.SiteIte
public import Lemmas.Flow.Step.SiteShape
public import Lemmas.Flow.Step.ShapeClasses
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Code3
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Code5
import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Code7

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
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

/-! ### The idle code -/

section
variable (P : Params) (L : Launch) (g : Nat)

/-- After a length load: the next site, unless the loaded bytes make no value (the thread
faults). -/
@[expose]
def afterNc (e : Event) (s : IdleSite) : Option (Option IdleSite) :=
  match e.kind with
  | .nc _ bs =>
    match rebuild 3 bs with
    | .ok _ => some (some s)
    | .error _ => none
  | _ => none

/-- The successor after an event of the idle code. -/
@[expose]
def isucc (s : IdleSite) (e : Event) : Option (Option IdleSite) :=
  match s with
  | .ldA => afterNc e (idleAfterA P)
  | .ldB => afterNc e .bar
  | .bar => some (some .ret)
  | .ret => none

end

/-- The idle code as a code machine. -/
@[expose, reducible] def idle (P : Params) (L : Launch) (g : Nat) :
    Flow.Code kernel Assumptions.all L g where
  D := IdleSite
  init := idleFirst P L g
  pc := IdleSite.pc
  facts := fun s => Flow.factsFrom (Flow.live s.pc) (idleVal P L g)
  inv := fun _ => True
  next := isucc P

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

/-- The registers' values: the idle code's table at its first event, else the entry table. -/
@[expose]
def headVal : Site → Nat → Value
  | .idle => idleVal P L g
  | _ => entryVal L g

/-- The facts at a site: the index exit's are the index role's control table at its first
event (`ixFacts`), every other site's the live registers of `headVal`'s table. -/
abbrev headFacts : Site → List (Nat × Value)
  | .index => ixFacts P L g (ixFirst P L g).2 (ixFirst P L g).1
  | .smr => Flow.factsFrom (Flow.live 1842) (entryVal L g)
  | .hsh => Flow.factsFrom (Flow.live 1843) (entryVal L g)
  | .mma => Flow.factsFrom (Flow.live 1853) (entryVal L g)
  | .tma => Flow.factsFrom (Flow.live 2165) (entryVal L g)
  | .idle => Flow.factsFrom (Flow.live (idleFirst P L g).pc) (idleVal P L g)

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

/-- Warpgroup 1's head as a code machine. -/
@[expose, reducible] def code (P : Params) (L : Launch) (g : Nat) :
    Flow.Code kernel Assumptions.all L g where
  D := Site
  init := .smr
  pc := Site.pc P L g
  facts := headFacts P L g
  inv := fun _ => True
  next := succ

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
end

public section
-- Merged from Seg.lean
/-! # Warpgroup 1's segment tactics

The walks after the head shuffle read the parameters; they run with `p0_eq` (`param_0`'s bytes
explicit) in context, which `seg_sym` uses to evaluate the code's `ld.param`s. `w1_seg` closes a
segment by the table's terms. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Wg1
open PTX PTX.Proof PTX.Flow

/-- No assumption gives an integer instruction a rule of its own at a pc outside the audited
parameter-pointer, shared-pointer and peer-score sites (`asms_localRule_int`). -/
scoped macro_rules
  | `(tactic| sym_local_none) => `(tactic| (
      intro t ht a ha
      exact asms_localRule_int (t := t) (by rw [ht]; decide) (by rw [ht]; decide)
        (by rw [ht]; decide) (by simp [Assumptions.peerPackRule, Assumptions.peerPack, ht]) a ha))

/-- A branch on a parameter the walk reads as bytes where the table writes `pw`, `pw8`: decided
by the case split's hypothesis up to unfolding. -/
scoped macro_rules
  | `(tactic| sym_decide) => `(tactic| first
      | assumption
      | exact Bool.eq_false_iff.mpr (by assumption))

/-- Warpgroup 1's segments, closed by the table's terms. -/
macro "w1_seg" : tactic => `(tactic| (intro t h; seg_fp h using first | rfl | sym_close))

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
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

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

/-- **The event a state of the head fires is the event of its site.** -/
theorem shape (hp : Pre P L m) : (code P L g).Shape (Ev L g) := by
  refine Code.Shape.of_at fun s => ?_
  site_shape s
    skip_by (intro _ _ _ _ _ _ _ _; exact trivial)
    unfolding [Ev]
    reg_vals [headVal, entryVal, entryVals, lookupLit]
    addr_by (rw [hp.block])

theorem ishapeAt_bar (hp : Pre P L m) : (idle P L g).ShapeAt IEv .bar := by
  intro t ins e o hat _ hc hf
  obtain rfl := Option.some.inj (hc.symm.trans Flow.code_2604)
  have h1 : t.regs 923 = some (w32 (i32 12)) :=
    holds_mem (atD_holds hat) (mem_factsFrom (by decide +kernel))
  have h2 : t.regs 924 = some (w32 (i32 384)) :=
    holds_mem (atD_holds hat) (mem_factsFrom (by decide +kernel))
  exact shape_barSyncN_block (id := i32 12) (n := i32 384) hf
    (by simp only [readBits, readReg, h1]; rfl) (by decide)
    (by simp only [readBits, readReg, h2]; rfl) (by rw [hp.block]; decide) (by rw [hp.block])
    (by simp only [IEv]; rfl)

/-- **The event a state of the idle code fires is the event of its site.** -/
theorem ishape (hp : Pre P L m) : (idle P L g).Shape IEv := by
  refine Code.Shape.of_at fun s => ?_
  site_shape s except [.bar => (fun {_ _ _ _} => ishapeAt_bar hp)]
    unfolding [IEv]
    reg_vals [idleVal, idleVals, entryVal, entryVals, lookupLit]
    addr_by (rw [hp.block])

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

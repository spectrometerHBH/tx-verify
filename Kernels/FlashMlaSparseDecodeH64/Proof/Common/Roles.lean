-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg1.Core
public import Kernels.FlashMlaSparseDecodeH64.Assumptions
public import Kernels.FlashMlaSparseDecodeH64.Proof.Dequant.Data.Trace
public import Kernels.FlashMlaSparseDecodeH64.Proof.Index.StrictWalkC
public import Kernels.FlashMlaSparseDecodeH64.Proof.Lib.Launch
public import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.RefNext
public import Kernels.FlashMlaSparseDecodeH64.Proof.Mma.Machine
public import Kernels.FlashMlaSparseDecodeH64.Proof.Startup.Shape
public import Kernels.FlashMlaSparseDecodeH64.Proof.Tma.RefNext
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Events
public import Kernels.FlashMlaSparseDecodeH64.Proof.Wg0.Control.SuccPc
public import Kernels.FlashMlaSparseDecodeH64.Spec
public import Lemmas.Hw.Tmem.PairProtocol
public import Lemmas.V5.Frame
public import Lemmas.V5.Glue
public import Lemmas.V5.ThreadKit
public import Tactics.KernelRfl

public section

/-! # The roles of the FlashMLA kernel and the thread machine glued from them

Every thread runs the startup (pcs 0–102) and then the warpgroup its exit selects: warpgroup 0
(`wg0`, pc 103), warpgroup 1 (`wg1`, pc 1842) or warpgroup 2 (`dequant`, pc 2606). Warpgroup 1
dispatches once more, on the shuffled warp index, to the MMA warp (`mma`, pc 1853), the TMA warp
(`tma`, pc 2162), the index warp (`index`, pc 2332) or the idle code (`idle`, pc 2587); its head and
the idle code are the `Wg1` role. The regions are `Common/Sites.lean`.

The startup dispatches to one of three warpgroups on V5, with the ghost ledger `Cls`. Warpgroup
1 loops through its head and its four sub-roles. The entry gates `sel` and `subSel` choose which
role receives the startup state. On a failed gate, the entry stub stops after its first event.

**The slots.** Each role has one slot below, a fragment that stops at its
first event: `startupCode` (whose exits `startupEnter` are none, so no thread leaves it),
`wg0Code`, `dequantCode`, `wg1HeadCode` (whose exits `wg1Enter` are none), `mmaCode`, `tmaCode`,
`indexCode` and `idleCode`. A role lane replaces its slot, one at a time:

1. replace the body of its slot by its machine (`<Role>.code P L g`, imported from
   `<Role>/Machine.lean`; the slot's unused `_P` binder becomes `P`), and for the startup and
   the warpgroup 1 head the exit map (`startupEnter`, `wg1Enter`) by the machine's exit states;
2. its entry's gate in `sel` (or `subSel`) is in place: the startup's entries pass when the
   recorded words are the launch's, and warpgroup 0 and 2 are entered with the launch's warp
   word (`warpW L g`, the stub's `_w`); the sub-entries pass on the launch's warp (`subOk`);
3. if its machine needs counts of the thread's events, add a constructor to `Cls` and its case
   to `cls` (a class is never removed);
4. replace its slots in `Common/Table.lean` (`<role>J`, `<role>Ev`) by its reference invariant and
   shape table, and add its hand-off (the concrete state of the previous fragment's exit state is
   one of its first state) to the soundness proof.

Nothing else in this file changes; no file above `Common/` names a slot. -/

/-! # The role regions of the FlashMLA kernel, as data

The kernel's 3,612 instructions split into a startup that every thread runs and the code of six
roles. Each fragment has a region of the code (half-open intervals) and the pcs where control may
leave it (`SiteRegion`); the table is read from the PTX (labels, branches and the warp tests of the
two dispatches):

| fragment | threads | region | exits |
|---|---|---|---|
| startup | all 384 | 0–103 | 103, 1842, 2606 |
| warpgroup 0 (`Wg0`) | warps 0–3 | 103–1841 (loop 103–1146, epilogue 1147–1841) | 3611 |
| warpgroup 1 head (`Wg1`) | warps 4–7 | 1842–1850 | 1850, 2162, 2332, 2587 |
| MMA (`Mma`) | warp 4, elected lane | 1850–2161 | 2162, 2332, 2587, 3611 |
| TMA (`Tma`) | warp 5, elected lane | 2162–2331 | 2332, 2587, 3611 |
| index (`Index`) | warp 7 | 2332–2586 | 2587, 3611 |
| warpgroup 1 idle (`Wg1`) | warp 6, the other lanes of 4 and 5 | 2587–2605 | 3611 |
| warpgroup 2 (`Dequant`) | warps 8–11 | 2606–3610 | 3611 |

The startup ends at the CTA barrier's dispatch on the shuffled warpgroup index, which reaches the
`setmaxnreg` of warpgroup 0 (103), 1 (1842) or 2 (2606). Warpgroup 1 dispatches once more on the
shuffled warp index (1844–1849). A role region contains the dispatch tests that follow its code (a
finished role walks the remaining tests to the common `ret` at 3611); the first instructions of
the roles those tests could reach are its exits, which the role's own facts on the warp index
exclude. The MMA and TMA warps' lanes that lose their election continue in the idle code, so 2587
is an exit of both. `closed` checks every region on the decoded program by evaluation and
`covered` that the regions cover the code.

**Entries are event instructions.** A fragment's first state, and so the pc its dispatch passes
to (`Entry.pc`, `SubEntry.pc` in `Common/Roles.lean`), is the role's first *event* instruction: a
code machine has states only at event instructions, and a stub at an entry fires its event
(`eventBoundary`). The prefix before it (warpgroup 1's election mask moves at 1850–1852
and 2162–2164, the idle code's parameter loads and tests at 2587–2595) is walked by the step of the
previous fragment's last event. The warpgroups' entries 103, 1842 and 2606 are their `setmaxnreg`;
the MMA and TMA warps' are their elections (1853, 2165); the idle code's is the first of its
events the launch reaches (`idleFirst`, `Lib/Idle.lean`). -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Sites
open PTX

@[expose]
def startup : SiteRegion := ⟨[(0, 104), (1842, 1843), (2606, 2607)], [103, 1842, 2606]⟩

@[expose]
def wg0 : SiteRegion := ⟨[(103, 1842), (3611, 3612)], [3611]⟩

@[expose]
def wg1Head : SiteRegion :=
  ⟨[(1842, 1851), (2162, 2163), (2332, 2333), (2587, 2588)], [1850, 2162, 2332, 2587]⟩

@[expose]
def mma : SiteRegion :=
  ⟨[(1850, 2163), (2332, 2333), (2587, 2588), (3611, 3612)], [2162, 2332, 2587, 3611]⟩

@[expose]
def tma : SiteRegion := ⟨[(2162, 2333), (2587, 2588), (3611, 3612)], [2332, 2587, 3611]⟩

@[expose]
def index : SiteRegion := ⟨[(2332, 2588), (3611, 3612)], [2587, 3611]⟩

@[expose]
def wg1Idle : SiteRegion := ⟨[(2587, 2606), (3611, 3612)], [3611]⟩

@[expose]
def dequant : SiteRegion := ⟨[(2606, 3612)], [3611]⟩

/-- All fragments. -/
@[expose]
def all : List SiteRegion := [startup, wg0, wg1Head, mma, tma, index, wg1Idle, dequant]

/-- **Every region is closed up to its exits.** -/
theorem closed : all.all (SiteRegion.closed kernel) = true := by
  kernel_rfl

/-- **The regions cover the code**: every pc of the program lies in a region. -/
theorem covered : (List.range 3612).all (fun pc =>
    all.any (fun d => CodeCheck.inRegion d.region pc)) = true := by
  decide +kernel

/-- The program has 3,612 instructions, the last the `ret` at 3611 every role exits through. -/
theorem code_length : kernel.code.length = 3612 := kernel_code_length

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Sites

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX PTX.Proof

noncomputable section

/-! ### The roles -/

/-- **The roles of the kernel**, one per lane directory. -/
inductive RoleName where
  | startup
  | wg1
  | index
  | tma
  | mma
  | dequant
  | wg0
  deriving DecidableEq, Repr

/-- The roles. -/
@[expose]
def RoleName.all : List RoleName := [.startup, .wg1, .index, .tma, .mma, .dequant, .wg0]

/-- The regions of each role's code (`Common/Sites.lean`). -/
@[expose]
def RoleName.decls : RoleName → List SiteRegion
  | .startup => [Sites.startup]
  | .wg1 => [Sites.wg1Head, Sites.wg1Idle]
  | .index => [Sites.index]
  | .tma => [Sites.tma]
  | .mma => [Sites.mma]
  | .dequant => [Sites.dequant]
  | .wg0 => [Sites.wg0]

/-- The role a thread runs after the startup, by its warp index `w` (`warpOf`) and, in warps 4
and 5, whether the lane won its warp's election: warps 0–3 run warpgroup 0, the elected lane of
warp 4 the MMA code and of warp 5 the TMA code, warp 7 the index code, warps 8–11 warpgroup 2,
and warp 6 and the other lanes of warps 4 and 5 the idle code of warpgroup 1. -/
@[expose]
def roleOfWarp (w : Nat) (elected : Bool) : RoleName :=
  if w < 4 then .wg0
  else if w = 4 then (if elected then .mma else .wg1)
  else if w = 5 then (if elected then .tma else .wg1)
  else if w = 7 then .index
  else if w < 8 then .wg1
  else .dequant

/-- The role of thread `g` after the startup. -/
@[expose]
def roleOf (L : Launch) (g : Nat) (elected : Bool) : RoleName := roleOfWarp (warpOf L g) elected

/-! ### Entries -/

/-- The entries of the startup's dispatch. -/
inductive Entry where
  | wg0
  | wg1
  | dequant
  deriving DecidableEq, Repr

/-- The first pc of an entry: its warpgroup's `setmaxnreg`. -/
@[expose]
def Entry.pc : Entry → Nat
  | .wg0 => 103
  | .wg1 => 1842
  | .dequant => 2606

/-- The entries of warpgroup 1's dispatch. -/
inductive SubEntry where
  | mma
  | tma
  | index
  | idle
  deriving DecidableEq, Repr

/-- The first pc of a sub-entry: the sub-role's first event instruction (the head walks the
local prefix before it). The idle code's and the index warp's depend on the launch
(`idleFirst`, `ixFirst`). -/
@[expose]
def SubEntry.pc (P : Params) (L : Launch) (g : Nat) : SubEntry → Nat
  | .mma => 1853
  | .tma => 2165
  | .index => (ixFirst P L g).1.pc
  | .idle => (idleFirst P L g).pc

/-! ### The slots: one fragment per role (the startup, warpgroup 1's head and idle code, the MMA
and TMA warps, the index warp, and warpgroups 0 and 2 are real) -/

/-- The registers used by the trace proofs at each state of a native role. -/
structure SiteFacts (K : Kernel) (A : List Assumption) (L : Launch) (g : Nat) where
  machine : V5.SiteMachine .deferred K A L g
  facts : machine.D → List (Nat × Value)

namespace SiteFacts

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

abbrev D (S : SiteFacts K A L g) := S.machine.D
abbrev init (S : SiteFacts K A L g) := S.machine.init
abbrev pc (S : SiteFacts K A L g) := S.machine.pc
abbrev sub (S : SiteFacts K A L g) := S.machine.sub
abbrev acc (S : SiteFacts K A L g) := S.machine.acc
abbrev inv (S : SiteFacts K A L g) := S.machine.inv
abbrev next (S : SiteFacts K A L g) := S.machine.next

/-- The concrete frame at a checkpoint with a known register table. -/
@[expose]
def AtD (S : SiteFacts K A L g) (d : S.D) (t : TState) : Prop :=
  t.pc = S.pc d ∧ t.sub = S.sub d ∧ t.acc = S.acc d ∧ t.fault = none ∧
    Holds t.regs (S.facts d)

end SiteFacts

/-- Attach the register facts used in local path proofs to a deferred machine. -/
@[expose, reducible]
def siteTable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}
    (machine : V5.SiteMachine .deferred K A L g) (facts : machine.D → List (Nat × Value)) :
    SiteFacts K A L g :=
  ⟨machine, facts⟩

/-- **Slot `Startup`**: the startup's fragment. -/
@[expose, reducible] def startupCode (_P : Params) (L : Launch) (g : Nat) :
    SiteFacts kernel Assumptions.all L g :=
  siteTable (Startup.siteMachine L g).toDeferred (Startup.facts L g)

/-- **Slot `Startup`**: the startup's exit states and the entry each passes to. -/
@[expose]
def startupEnter (_P : Params) (L : Launch) (g : Nat) :
    (startupCode _P L g).D → Option Entry :=
  fun d => (Startup.exitOf d).map fun
    | .wg0 => .wg0
    | .wg1 => .wg1
    | .wg2 => .dequant

/-- **Slot `Wg0`**: warpgroup 0's fragment, entered with the warp word `w`: the word the
startup's second shuffle recorded, which the gate `sel` checks to be the launch's (`warpW L g`),
so `frag` passes `warpW L g`: warpgroup 0's control machine (`Wg0/Control/Machine.lean`). -/
@[expose, reducible] def wg0Code (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) :
    SiteFacts kernel Assumptions.all L g :=
  siteTable (Wg0.Control.sites P L g w) (Wg0.Control.facts P L g w)

/-- **Slot `Dequant`**: warpgroup 2's fragment (`Dequant/Control/Machine.lean`), entered with
the warp word `w` (as `wg0Code`). -/
@[expose, reducible] def dequantCode (P : Params) (L : Launch) (g : Nat) (w : BitVec 64) :
    SiteFacts kernel Assumptions.all L g :=
  siteTable (Dequant.Control.sites P L g w) (Dequant.Control.facts P L g)

/-- **Slot `Wg1`**: warpgroup 1's head (the dispatch on the warp index). -/
@[expose, reducible] def wg1HeadCode (P : Params) (L : Launch) (g : Nat) :
    SiteFacts kernel Assumptions.all L g :=
  siteTable (Wg1.headSiteMachine .deferred P L g) (Wg1.headFacts P L g)

/-- **Slot `Wg1`**: the head's exit states and the sub-entry each passes to. -/
@[expose]
def wg1Enter (P : Params) (L : Launch) (g : Nat) :
    (wg1HeadCode P L g).D → Option SubEntry :=
  fun d => (Wg1.exitOf d).map fun
    | .mma => .mma
    | .tma => .tma
    | .index => .index
    | .idle => .idle

/-- **Slot `Wg1`**: the idle code. -/
@[expose, reducible] def idleCode (P : Params) (L : Launch) (g : Nat) :
    SiteFacts kernel Assumptions.all L g :=
  siteTable (Wg1.idleSite P L g) (idleEnd P L g)

/-- **Slot `Mma`**: the MMA warp's fragment (`Mma/Machine.lean`), from its election at pc 1853:
the head runs the three moves at 1850–1852 before it. -/
@[expose, reducible] def mmaCode (P : Params) (L : Launch) (g : Nat) :
    SiteFacts kernel Assumptions.all L g :=
  siteTable (Mma.sites P L g) (Mma.facts P L g)

/-- **Slot `Tma`**: the TMA warp's fragment, from its election at pc 2165:
the head runs the three moves at 2162–2164 before it. -/
@[expose, reducible] def tmaCode (P : Params) (L : Launch) (g : Nat) :
    SiteFacts kernel Assumptions.all L g :=
  siteTable (Tma.sites P L g) (Tma.facts P L g)

/-- **Slot `Index`**: the index warp's fragment (`Index/Machine.lean`), from its first event
`ixFirst`: the head walks the parameter prefix (pcs 2332–2359) before it. -/
@[expose, reducible] def indexCode (P : Params) (L : Launch) (g : Nat) :
    SiteFacts kernel Assumptions.all L g :=
  siteTable (Index.sites P L g) (fun d => ixFacts P L g d.c d.site)

/-! ### The glue -/

/-- The native machine at each warpgroup 1 sub-role. -/
@[expose, reducible]
def subSites (P : Params) (L : Launch) (g : Nat) :
    SubEntry → V5.SiteMachine .deferred kernel Assumptions.all L g
  | .mma => Mma.sites P L g
  | .tma => Tma.sites P L g
  | .index => Index.sites P L g
  | .idle => Wg1.idleSite P L g

/-- The facts required by the register-table proofs of warpgroup 1. -/
@[expose, reducible]
def subFacts (P : Params) (L : Launch) (g : Nat) :
    (i : SubEntry) → (subSites P L g i).D → List (Nat × Value)
  | .mma => Mma.facts P L g
  | .tma => Tma.facts P L g
  | .index => (indexCode P L g).facts
  | .idle => (idleCode P L g).facts

/-- Register-table view of each native warpgroup 1 sub-role. -/
@[expose, reducible] def subFrag (P : Params) (L : Launch) (g : Nat) (i : SubEntry) :
    SiteFacts kernel Assumptions.all L g :=
  siteTable (subSites P L g i) (subFacts P L g i)

/-- The launch's warp for each sub-role: the head's word (the warp index lane 0 sent) is `4` at
the MMA exit, `5` at the TMA exit and `7` for the index code; the idle exit is reached on any
other word of warpgroup 1 (warp 6) or by a lane of warp 4 or 5 that lost its election. -/
@[expose]
def subOk (L : Launch) (g : Nat) : SubEntry → Bool
  | .mma => warpOf L g == 4
  | .tma => warpOf L g == 5
  | .index => warpOf L g == 7
  | .idle => 4 ≤ warpOf L g && warpOf L g < 7

/-- The gates of warpgroup 1's dispatch: the sub-role each exit state enters, when the launch's
warp is the one the head's word selected (`subOk`). In an execution the gate passes: the head's
shuffle returns the launch's warp word (`Common/Recv.lean`). -/
@[expose]
def subSel (P : Params) (L : Launch) (g : Nat) :
    SubEntry → (wg1HeadCode P L g).D → Option SubEntry :=
  fun r _ => if subOk L g r then some r else none

/-- The returns to the head: an MMA or TMA lane that lost its election, at the idle code's first
event (`Mma.Site.leave (idleFirst P L g)`, `Tma.Site.leave …`), enters the idle code through the
head's idle exit. -/
@[expose]
def subBack (P : Params) (L : Launch) (g : Nat) :
    (i : SubEntry) → (subFrag P L g i).D → Option (wg1HeadCode P L g).D
  | .mma => fun d => match d.site with
    | .leave p => if p = idleFirst P L g then some Wg1.Site.idle else none
    | _ => none
  | .tma => fun d => match d.site with
    | .leave p => if p = idleFirst P L g then some Wg1.Site.idle else none
    | _ => none
  | _ => fun _ => none

/-- Register facts of a branch or loop state. -/
@[expose, reducible]
def dispatchFacts {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} {ι : Type}
    (P : SiteFacts K A L g) (R : ι → SiteFacts K A L g) : P.D ⊕ (Σ i, (R i).D) → List (Nat × Value)
  | .inl d => P.facts d
  | .inr ⟨i, d⟩ => (R i).facts d

section DispatchTables

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat} {ι : Type}

abbrev enterTable (P : SiteFacts K A L g) (R : ι → SiteFacts K A L g) :=
  V5.SiteMachine.enter P.machine (fun i => (R i).machine)

abbrev backEnterTable (P : SiteFacts K A L g) (R : ι → SiteFacts K A L g) :=
  V5.SiteMachine.backEnter P.machine (fun i => (R i).machine)

variable {P : SiteFacts K A L g} {R : ι → SiteFacts K A L g} {exit : P.D → Option ι}

theorem enterTable_none {d : P.D} (h : exit d = none) : enterTable P R exit d = .inl d :=
  V5.SiteMachine.enter_none (P := P.machine) (R := fun i => (R i).machine) h

theorem enterTable_some {d : P.D} {i : ι} (h : exit d = some i) :
    enterTable P R exit d = .inr ⟨i, (R i).init⟩ :=
  V5.SiteMachine.enter_some (P := P.machine) (R := fun i => (R i).machine) h

end DispatchTables

/-- An exit selects its role when the register gate passes, or its entry stub. -/
@[expose, reducible]
def selectRole {D ι E : Type} (enter : D → Option E) (select : E → D → Option ι)
    (d : D) : Option (ι ⊕ E) :=
  (enter d).map fun r => match select r d with
    | some i => .inl i
    | none => .inr r

theorem selectRole_none {D ι E : Type} {enter : D → Option E} {select : E → D → Option ι} {d : D} :
    selectRole enter select d = none ↔ enter d = none := by
  simp [selectRole]

/-- **The gates of the startup's dispatch**: an exit state enters its fragment when the two words
the startup's shuffles recorded are the launch's (`wgW`, `warpW`); the fragments are entered with
the launch's warp word. In an execution the gate passes (`Common/Recv.lean`): a shuffle returns
the word its source lane sent. -/
@[expose]
def sel (P : Params) (L : Launch) (g : Nat) :
    Entry → (startupCode P L g).D → Option Entry :=
  fun r d => if d.x1 = wgW L g ∧ d.x2 = warpW L g then some r else none

/-! ### The ghost ledger -/

/-- **The classes of events the thread machine counts**: all events (the position in the
trace), the warp shuffles (the instances of the warp collectives) and undefined behaviour. A role
lane adds the classes its reference invariant counts. -/
inductive Cls where
  | all
  | shfl
  | ub
  /-- The mbarrier initializations (the startup's ledger). -/
  | mbInit
  /-- The events on CTA barrier 0 (the startup's barrier). -/
  | bar0
  /-- The paired Tensor Memory operations (the startup's and warpgroup 0's `RefT`, `TmemAt`). -/
  | tmem
  /-- The MMA warp's classes (`Mma/Cnt.lean`). -/
  | mma (c : Mma.Cnt)
  /-- Warpgroup 2's classes (`Dequant/Cnt.lean`). -/
  | dequant (c : Dequant.Cnt)
  /-- The TMA warp's classes (`Tma/Cnt.lean`). -/
  | tma (c : Tma.Cnt)
  /-- The index warp's classes (`Index/Cnt.lean`). -/
  | index (c : Index.Cnt)
  /-- Warpgroup 0's classes (`Wg0/Cnt.lean`). -/
  | wg0 (c : Wg0.Cnt)
  deriving DecidableEq, Repr

/-- The events of each class. -/
@[expose]
def cls : Cls → Event → Bool
  | .all => fun _ => true
  | .shfl => Execution.isShfl
  | .ub => fun e => match e.kind with | .ub _ => true | _ => false
  | .mbInit => isMbInit
  | .bar0 => isBar0
  | .tmem => Tmem.Pair.isTmemOp
  | .mma c => Mma.cls c
  | .dequant c => Dequant.cls c
  | .tma c => Tma.cls c
  | .index c => Index.cls c
  | .wg0 c => Wg0.cls c

/-- A stub consumes its entry event and leaves the followed state. -/
@[expose, reducible]
def stubSite (L : Launch) (g pc : Nat) (ok : Prop) :
    V5.SiteMachine .deferred kernel Assumptions.all L g where
  D := Unit
  init := ()
  pc _ := pc
  AtD _ t := t.pc = pc ∧ t.sub = 0 ∧ t.acc = [] ∧ t.fault = none ∧ True
  atD_pc h := h.1
  atD_fault h := h.2.2.2.1
  guardOk _ := V5.Cert.SiteGuardTrue []
  guardOk_sound _ hg := V5.guardHolds_of_facts (facts := []) trivial hg
  inv _ := ok
  next _ _ := some none

/-- A stub's entry is an unguarded event instruction. -/
theorem stubSite_step {L : Launch} {g pc : Nat} {ok : Prop}
    (h : ok → eventBoundary kernel pc = true) (d : Unit) : (stubSite L g pc ok).StepAt d where
  site := fun hi => by
    have hs := h hi
    unfold eventBoundary at hs
    split at hs
    · rename_i ins hc
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        Option.isNone_iff_eq_none] at hs
      exact ⟨ins, hc, hs.2, by rw [hs.1]; trivial⟩
    · exact absurd hs Bool.false_ne_true
  step := fun _ _ _ _ _ => .inl (.inl rfl)

/-- The real sub-role or checked entry stub selected by the warp index. -/
@[expose, reducible]
def wg1Parts (P : Params) (L : Launch) (g : Nat) :
    SubEntry ⊕ SubEntry → V5.SiteMachine .deferred kernel Assumptions.all L g
  | .inl i => subSites P L g i
  | .inr r => stubSite L g (SubEntry.pc P L g r) (eventBoundary kernel (SubEntry.pc P L g r) = true)

/-- Register facts of each branch of the native loop. -/
@[expose, reducible]
def wg1PartFacts (P : Params) (L : Launch) (g : Nat) :
    (i : SubEntry ⊕ SubEntry) → (wg1Parts P L g i).D → List (Nat × Value)
  | .inl i => subFacts P L g i
  | .inr _ => fun _ => []

@[expose, reducible]
def wg1PartTable (P : Params) (L : Launch) (g : Nat) (i : SubEntry ⊕ SubEntry) :
    SiteFacts kernel Assumptions.all L g :=
  siteTable (wg1Parts P L g i) (wg1PartFacts P L g i)

/-- MMA and TMA lanes that lose their election return to the head's idle handoff. -/
@[expose, reducible]
def wg1Return (P : Params) (L : Launch) (g : Nat) :
    (i : SubEntry ⊕ SubEntry) → (wg1Parts P L g i).D → Option Wg1.Site
  | .inl i => subBack P L g i
  | .inr _ => fun _ => none

/-- Warpgroup 1's head, sub-roles and idle handoffs in the V5 dispatcher. -/
@[expose, reducible]
def wg1Loop (P : Params) (L : Launch) (g : Nat) :=
  (Wg1.headSiteMachine .deferred P L g).loop (wg1Parts P L g)
    (selectRole (wg1Enter P L g) (subSel P L g)) (wg1Return P L g)

/-- The loop's register-table predicates are derived from its native machine. -/
@[expose, reducible]
def wg1Code (P : Params) (L : Launch) (g : Nat) : SiteFacts kernel Assumptions.all L g :=
  siteTable (wg1Loop P L g) (dispatchFacts (wg1HeadCode P L g) (wg1PartTable P L g))

/-- The selected warpgroup's site machine. -/
@[expose, reducible]
def warpgroupSite (P : Params) (L : Launch) (g : Nat) :
    Entry → V5.SiteMachine .deferred kernel Assumptions.all L g
  | .wg0 => Wg0.Control.sites P L g (warpW L g)
  | .wg1 => wg1Loop P L g
  | .dequant => Dequant.Control.sites P L g (warpW L g)

@[expose, reducible]
def warpgroupFacts (P : Params) (L : Launch) (g : Nat) :
    (i : Entry) → (warpgroupSite P L g i).D → List (Nat × Value)
  | .wg0 => Wg0.Control.facts P L g (warpW L g)
  | .wg1 => (wg1Code P L g).facts
  | .dequant => Dequant.Control.facts P L g

/-- The register-table view of the selected warpgroup. -/
@[expose, reducible]
def frag (P : Params) (L : Launch) (g : Nat) (i : Entry) :
    SiteFacts kernel Assumptions.all L g :=
  siteTable (warpgroupSite P L g i) (warpgroupFacts P L g i)

section
variable {P : Params} {L : Launch} {g : Nat}

theorem wg1Enter_eq (d : Wg1.Site) :
    V5.SiteMachine.enter (Wg1.headSiteMachine .deferred P L g) (wg1Parts P L g)
        (selectRole (wg1Enter P L g) (subSel P L g)) d =
      enterTable (wg1HeadCode P L g)
        (wg1PartTable P L g)
        (selectRole (wg1Enter P L g) (subSel P L g)) d := rfl

theorem wg1Next_eq (d : (wg1Code P L g).D) (e : Event) :
    (wg1Loop P L g).next d e = (wg1Code P L g).next d e := rfl

end

section
variable {P : Params} {L : Launch} {g : Nat}

theorem wg1At_iff (d : (wg1Code P L g).D) (t : TState) :
    (wg1Loop P L g).AtD d t ↔ (wg1Code P L g).AtD d t := by
  rcases d with d | ⟨i, d⟩
  · rfl
  · rcases i with i | r
    · cases i <;> rfl
    · rfl

theorem wg1Inv_iff (d : (wg1Code P L g).D) :
    (wg1Loop P L g).inv d ↔ (wg1Code P L g).inv d := by
  rcases d with d | ⟨i, d⟩
  · rfl
  · rcases i with i | r
    · cases i <;> rfl
    · rfl

theorem wg1Pc_eq (d : (wg1Code P L g).D) :
    (wg1Loop P L g).pc d = (wg1Code P L g).pc d := by
  rcases d with d | ⟨i, d⟩
  · rfl
  · rcases i with i | r
    · cases i <;> rfl
    · rfl

end

/-- The launched warpgroup's site machine, or a stub at its entry. -/
@[expose, reducible]
def threadParts (P : Params) (L : Launch) (g : Nat) :
    Entry ⊕ Entry → V5.SiteMachine .deferred kernel Assumptions.all L g
  | .inl i => warpgroupSite P L g i
  | .inr r => stubSite L g (Entry.pc r) True

/-- The register facts of the selected warpgroup or its entry stub. -/
@[expose, reducible]
def threadPartFacts (P : Params) (L : Launch) (g : Nat) :
    (i : Entry ⊕ Entry) → (threadParts P L g i).D → List (Nat × Value)
  | .inl i => warpgroupFacts P L g i
  | .inr _ => fun _ => []

@[expose, reducible]
def threadPartTable (P : Params) (L : Launch) (g : Nat) (i : Entry ⊕ Entry) :
    SiteFacts kernel Assumptions.all L g :=
  siteTable (threadParts P L g i) (threadPartFacts P L g i)

/-- The startup dispatches to its chosen warpgroup. -/
@[expose, reducible]
def threadDispatch (P : Params) (L : Launch) (g : Nat) :=
  (Startup.siteMachine L g).toDeferred.branch (threadParts P L g)
    (selectRole (startupEnter P L g) (sel P L g))

/-- The startup dispatch and ghost ledger in the deferred site machine. -/
@[expose, reducible]
def threadSite (P : Params) (L : Launch) (g : Nat) :
    V5.SiteMachine .deferred kernel Assumptions.all L g :=
  (threadDispatch P L g).counted cls

section
variable {P : Params} {L : Launch} {g : Nat}

theorem wg1Part_next (i : SubEntry ⊕ SubEntry) (d : (wg1Parts P L g i).D) (e : Event) :
    (wg1Parts P L g i).next d e = (wg1PartTable P L g i).next d e := rfl

theorem wg1Return_inl (i : SubEntry) (d : (subFrag P L g i).D) :
    wg1Return P L g (.inl i) d = subBack P L g i d := by
  cases i <;> rfl

theorem threadPart_next (i : Entry ⊕ Entry) (d : (threadParts P L g i).D) (e : Event) :
    (threadParts P L g i).next d e = (threadPartTable P L g i).next d e := rfl

theorem threadEnter_eq (d : Startup.D) :
    V5.SiteMachine.enter (Startup.siteMachine L g).toDeferred (threadParts P L g)
        (selectRole (startupEnter P L g) (sel P L g)) d =
      enterTable (startupCode P L g) (threadPartTable P L g)
        (selectRole (startupEnter P L g) (sel P L g)) d := rfl

end

/-- The native machine with the strict interpretation used by concrete-event proofs. -/
@[expose, reducible] def thread (P : Params) (L : Launch) (g : Nat) :
    V5.SiteMachine .inline kernel Assumptions.all L g :=
  (threadSite P L g).toInline

theorem threadStub_next {P : Params} {L : Launch} {g : Nat} {r : Entry} {u : Unit}
    {n : Cls → Nat} {e : Event} :
    (thread P L g).next (.inr ⟨.inr r, u⟩, n) e = some none := rfl

theorem threadSite_next (P : Params) (L : Launch) (g : Nat)
    (d : (thread P L g).D) (e : Event) :
    (threadSite P L g).next d e = (thread P L g).next d e := rfl

theorem thread_counted_next_some {P : Params} {L : Launch} {g : Nat}
    {d d' : (thread P L g).D} {e : Event}
    (h : (thread P L g).next d e = some (some d')) :
    (threadDispatch P L g).next d.1 e = some (some d'.1) ∧
      d'.2 = V5.SiteMachine.bump cls d.2 e :=
  V5.SiteMachine.counted_next_some (C := threadDispatch P L g) h

theorem thread_counted_next_dead {P : Params} {L : Launch} {g : Nat}
    {d : (thread P L g).D} {e : Event} :
    (thread P L g).next d e = none ↔ (threadDispatch P L g).next d.1 e = none :=
  V5.SiteMachine.counted_next_eq_none_iff (C := threadDispatch P L g)

/-- A step of a selected warpgroup appends the event to the ledger. -/
theorem thread_next_part {P : Params} {L : Launch} {g : Nat} (i : Entry ⊕ Entry)
    (d : (threadParts P L g i).D) (n : Cls → Nat) (e : Event) :
    (thread P L g).toMachine.next (some (.inr ⟨i, d⟩, n)) e =
      ((threadParts P L g i).next d e).map
        (Option.map fun a => (.inr ⟨i, a⟩, V5.SiteMachine.bump cls n e)) := by
  change ((threadDispatch P L g).counted cls).next (.inr ⟨i, d⟩, n) e = _
  rw [V5.SiteMachine.counted_next]
  let lift (a : (threadParts P L g i).D) : (threadDispatch P L g).D := .inr ⟨i, a⟩
  change (((threadParts P L g i).next d e).map (Option.map lift)).map
      (Option.map fun a => (a, V5.SiteMachine.bump cls n e)) = _
  rcases (threadParts P L g i).next d e with _ | (_ | a) <;> rfl

/-- The native control state after the first `k` events of the lane. -/
abbrev threadStateAt (P : Params) (L : Launch) (X : Execution) (g k : Nat) :
    Option (Option (thread P L g).D) :=
  V5.Frame.stateAt (threadSite P L) X g k

theorem threadState_zero {P : Params} {L : Launch} {X : Execution} {g : Nat} :
    threadStateAt P L X g 0 = some (some (thread P L g).init) :=
  V5.Frame.stateAt_zero

/-- Express the native successor with the existing role tables. -/
theorem threadState_succ {P : Params} {L : Launch} {X : Execution} {g k : Nat} {e : Event}
    (he : (X.tr g)[k]? = some e) :
    threadStateAt P L X g (k + 1) =
      (threadStateAt P L X g k).bind fun σ => (thread P L g).toMachine.next σ e := by
  unfold threadStateAt
  rw [V5.Frame.stateAt_succ (C := threadSite P L) he]
  congr 1
  funext σ
  cases σ <;> rfl

theorem threadState_of_le {P : Params} {L : Launch} {X : Execution} {g k : Nat}
    (hk : (X.tr g).length ≤ k) :
    threadStateAt P L X g k = threadStateAt P L X g (X.tr g).length :=
  V5.Frame.stateAt_of_le (C := threadSite P L) hk

theorem threadState_none_mono {P : Params} {L : Launch} {X : Execution} {g k n : Nat}
    (h : threadStateAt P L X g k = none) (hkn : k ≤ n) : threadStateAt P L X g n = none :=
  V5.Frame.stateAt_none_mono h hkn

/-- Only the events of the prefix determine the role machine's state. -/
theorem trace_state_congr {P : Params} {L : Launch} {X Y : Execution} {g k : Nat}
    (h : (Y.tr g).take k = (X.tr g).take k) :
    threadStateAt P L Y g k = threadStateAt P L X g k := by
  unfold threadStateAt V5.Frame.stateAt
  rw [h]

end
end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

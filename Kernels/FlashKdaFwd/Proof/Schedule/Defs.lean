-- SPDX-License-Identifier: Apache-2.0
module

import Kernels.FlashKdaFwd.Proof.Ref.Thread_Sound
public import Kernels.FlashKdaFwd.Proof.Progress.Progress
public import Kernels.FlashKdaFwd.Proof.Ref.Chain
public import Kernels.FlashKdaFwd.Proof.Protocol.Layout
public import Kernels.FlashKdaFwd.Proof.Top.Safety
public import Kernels.FlashKdaFwd.Proof.Ref.Kinds_Fires
public import Kernels.FlashKdaFwd.Proof.Protocol.UnionClass
public import Kernels.FlashKdaFwd.Proof.Ref.ParamBridge
public import Lemmas.Protocol.NamedBarReady
public import Lemmas.Protocol.NamedBarArrive
public import Lemmas.Hw.Step.CtaBarNamed
public import Lemmas.Protocol.UnitsTrace
public import Lemmas.Protocol.MbarUnitTx
public import Lemmas.Kernel.Goals

open PTX.V5 (okPoll arrivesOn arrivals okPoll_wait arrivesOn_arrive)

/-! # Schedule, poll obligations and lag -/

section

public section

/-!
# The progress instance on the real thread machine: definitions

Everything the progress skeleton (`Proof/Progress/Progress.lean`) is parametrized by, defined
for the generated thread machine `Thread.code L g` (state `Thread.D` = a site and three
register files).

* `siteCls`, `cls`: the class of a state by the kind of its site. A shuffle or an election is a
  warp collective; an `mbarrier.try_wait` is a poll; the matrix event of a warp matrix
  instruction (`mma`, `movmatrix`, the second event of `ldmatrix`, the first of `stmatrix`) is
  a matrix event; every other site is a free event (reads, stores, fences, mbarrier
  operations, issues, the arrival of a barrier or of a bulk-group wait, the row read of
  `ldmatrix`, the row write of `stmatrix`, a trap, the exit).
* `wkey`: the warp key of a thread (its block and its warp). `barG`: the participant warps of
  barrier 0 (all six) and of barrier 8 (the four compute warps).
* `pollEv`: the events a state fires, as the thread layer's step relation gives them. With this
  definition the premise `pollShape` is a tautology; what a poll state polls (which mbarrier,
  which parity) is a fact of followed states and is asked of the reference layer
  (`RefProgress.poll`, `Contract.lean`).
* `Nums`: the three numbers the time table and the rank read off a state and that only the
  reference layer can give in closed form: the tile count of the thread's block, the tile
  index of a state, and the number of counted events left.
* `timeAt`, `time`, `timed`: the time table. One block's timeline is: the startup at eight
  times the instruction index; then one slot of 16384 per tile, with the load leader's code
  (instructions 1403 to 2105) in the band from 2, the compute warps' code (2106 to 2944) in
  the band from 1024 at eight per instruction, the store leader's code (2945 to 3112) in the
  band from 8192; then the epilogue (from 3113) after the slot that follows the last tile. Twice
  the sub-step is added where an instruction has several events.
* `bar0Of`, `bar8Of`, `collOf`, `matBefore`: the counts of a thread's earlier `bar.sync 0`,
  named barriers, warp collectives and matrix events as functions of its position; the
  contract asks the reference layer for these equations.
* `Bar.round`, `Bar.poller`: for an mbarrier, how many successful polls a poller at tile `t`
  has made at most, and which threads poll it.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Progress

open PTX PTX.V5.Progress PTX.PCC PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Protocol

noncomputable section

/-- The class of a site, by its kind. -/
@[expose]
def siteCls : Thread.Site → Cls
  | .elect _ | .shfl _ => .coll
  | .mbarWait _ => .poll
  | .warpMma _ | .matrixMove _ | .matrixStore _ | .matrixLoadMx _ _ => .matrix
  | _ => .free

/-- The class of a state: the class of its site. -/
@[expose]
def cls (_g : Nat) (d : Thread.D) : Cls := siteCls d.site

/-- The warp key of a thread: its block and its warp. -/
@[expose]
def wkey (L : Launch) (g : Nat) : Nat × Nat := (g / L.block, g % L.block / 32)

/-- The lanes of a warp have one key. -/
theorem wkey_eq {L : Launch} {g h : Nat} (hs : SameWarp L g h) : wkey L g = wkey L h := by
  simp only [wkey]
  rw [hs.1.2.2, hs.2]

/-- The participant warps of the barriers: all six warps for barrier 0, the four compute warps
for barrier 8. -/
@[expose]
def barG (id w : Nat) : Prop := (id = 0 ∧ w < 6) ∨ (id = 8 ∧ w < 4)

/-- The events a state fires: the events of the instruction at its site, from a concrete state
of it. -/
@[expose]
def pollEv (L : Launch) (g : Nat) (d : Thread.D) (e : Event) : Prop :=
  ∃ t ins o, (Thread.code L g).AtD d t ∧ kernel.code[d.site.pc]? = some ins ∧
    Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o

/-- **The numbers of a state that the reference layer supplies in closed form.** -/
structure Nums where
  /-- The tile count of the thread's block. -/
  tiles : Nat → Nat
  /-- The tile index of a state of a thread: 0 before the tile loops, the index of the tile
  being worked on inside a loop, the tile count after the loops. -/
  tile : Nat → Thread.D → Nat
  /-- The counted events a thread at a state still has to make, at most. -/
  left : Nat → Thread.D → Nat

/-- The width of a tile's slot of the time table. -/
@[expose]
def slot : Nat := 16384

/-- The place of an instruction of the tile loops inside a slot. -/
@[expose]
def band (pc sub : Nat) : Nat :=
  if pc ≤ 2105 then 2 + (pc - 1403)
  else if pc ≤ 2944 then 1024 + 8 * (pc - 2106) + 2 * sub
  else 8192 + (pc - 2945)

/-- **The time of a position**: tile count `T`, tile index `t`, instruction index, sub-step. -/
@[expose]
def timeAt (T t pc sub : Nat) : Nat :=
  if pc ≤ 1402 then 8 * pc + 2 * sub
  else if pc ≤ 3112 then slot * (min t T + 1) + band pc sub
  else slot * (T + 2) + 8 * (pc - 3113) + 2 * sub

/-- **The time of a state.** -/
@[expose]
def time (I : Nums) (g : Nat) (d : Thread.D) : Nat :=
  timeAt (I.tiles g) (I.tile g d) d.site.pc d.site.sub

/-- **The time table over the thread machine.** -/
@[expose, reducible]
def timed (L : Launch) (I : Nums) : Timed .inline kernel Assumptions.all L :=
  ⟨fun g => Ref.siteMachine (Thread.code L g), time I⟩

/-- The rank of a state for the termination bound: the counted events left. -/
@[expose]
def rank (I : Nums) (g : Nat) (d : Thread.D) : Nat := I.left g d

/-! ### Counts as functions of the position -/

/-- The `bar.sync 0` a thread at instruction `pc` has made: the nine positions below `pc`. -/
@[expose]
def bar0Of (pc : Nat) : Nat := (bar0Pcs.filter (· < pc)).length

/-- The named barriers a compute thread at instruction `pc` and tile `tile` has made. -/
@[expose]
def bar8Of (pc tile : Nat) : Nat := if 2913 < pc ∧ pc ≤ 2944 then tile + 1 else tile

/-- The positions of the warp collectives of a warp, in program order: warp 0 also elects the
lane that initializes the mbarriers (61, 93), warp 4 first elects the load leader (32). -/
@[expose]
def collPcs (w : Nat) : List Nat :=
  if w = 0 then [48, 52, 55, 61, 87, 93, 312]
  else if w = 4 then [32, 48, 52, 55, 87, 312]
  else [48, 52, 55, 87, 312]

/-- The warp collectives a thread of warp `w` at instruction `pc` has made. -/
@[expose]
def collOf (w pc : Nat) : Nat := ((collPcs w).filter (· < pc)).length

/-- The matrix events of the current tile that a compute thread at a site has made: the matrix
instructions below the site's, and its own once the row write of an `stmatrix` is next; none
after the tile loop, where the tile index is the tile count. -/
@[expose]
def matBefore (s : Thread.Site) : Nat :=
  if 3113 ≤ s.pc then 0
  else (Proof.Top.matrixSites.filter (fun e => e.1 < s.pc)).length +
    (match s with
      | .matrixStoreWr _ _ => 1
      | _ => 0)

/-- The successful polls of an mbarrier that a poller at tile `t` has made, at most: one per
earlier tile of the barrier's stage. -/
@[expose]
def roundOf : Bar → Nat → Nat
  | .loadFull s, t | .loadEmpty s, t => uses 3 t s.val
  | .storeFull o, t | .storeEmpty o, t => uses 2 t o.val
  | .state, _ => 0

/-- The threads of block `c` that poll an mbarrier. -/
@[expose]
def pollerOf (L : Launch) (c : Nat) : Bar → Nat → Prop
  | .loadFull _, g | .storeEmpty _, g => g / L.block = c ∧ g % L.block < 128
  | .loadEmpty _, g => g = loadLeader L c
  | .storeFull _, g => g = storeLeader L c
  | .state, _ => True

end

end PTX.Kernels.FlashKdaFwd.Proof.Progress

end

public section

/-!
# The contract of the reference layer for progress and termination

`RefProgress L X I` is everything the progress instance and the termination bound need to know
about the threads of one consistent execution `X` beyond the machine's own step theorems. The
reference layer (`Proof/Ref/<Phase>`) owes it, phase by phase, for the numbers `I : Nums` it
chooses (`I.tile`, `I.tiles`, `I.left`). Every field but one is about ONE thread `g`: its
machine state `d` before its `k`-th event (`Frame.stateAt (Thread.code L) X g k = some (some
d)`, a "followed state") and counts over its first `k` events. In the reference layer's terms
each such field is a line of a phase's ledger or of its position facts.

Conventions the fields fix:

* the tile index `I.tile g d` is 0 up to the last `bar.sync 0` of the startup (instruction
  1402), the count `I.tiles g` from the first `bar.sync 0` of the epilogue (3113) on, and in
  between the index of the tile the thread works on; for a compute thread it advances at the
  jump back to the loop head, so the instructions 2914 to 2944 still belong to the tile whose
  named barrier (2913) was just made;
* the counts are those of `Defs.lean`: `bar0Of`, `bar8Of`, `collOf`, `matBefore`.

The fields, by use:

* `tracked`: the machines follow the execution (passed through to the premises).
* `tile_le`, `tile_start`, `tile_end`, `tile_matrix`: the tile index.
* `bar0`, `bar8`, `coll`, `matrix`: the ledgers of barrier arrivals, warp collectives and
  matrix events.
* `arrLoadEmpty`, `arrStoreFull`, `arrLoadFull`, `arrStoreEmpty`: lower bounds on a thread's
  mbarrier arrivals (and the load leader's issued loads) by its tile index: what it has done in
  the tiles before the current one. They turn the count-level blockers of `Proof/Protocol`
  ("the leader has made at most `n` arrivals") into "the blocker is at an earlier tile".
* `poll`: at a poll state, the polled mbarrier, who polls it, the parity of the poll, and an
  upper bound on the poller's successful polls by its tile index.
* `barStep`, `exitAt`: the state after a barrier event (a later instruction, a tile index
  that is not smaller); where the exit is.
* `collShape`, `collKind`, `matrixShape`, `matrixPrev`, `deadReleased`: the library's facts
  about whole-warp events that are not counts (`Sched.WarpCollRel.shape`, `CollLead.kind`,
  `Sched.MatrixFacts.shape`, its `last`, and `Sched.WarpCollRel.dead`), word for word. The
  library's remaining fact of this kind, `Sched.WarpCollRel.released` (two lanes at the same
  collective are released together: at `shfl.sync` 87 their last events are arrivals of one
  generation of `bar.sync 0`), is no field: it needs the safety goal, which this contract does
  not have, and is derived where the safety goal is at hand (`collReleased_of`, `Lag.lean`,
  from the fields `tracked`, `bar0`, `coll`, `collAt` and the protocol layer's barrier facts).
* `left_dec`: every step lowers the counted events left by the event's count.
* `region`, `collAt`, `pollStage`, `arrState` (added last, by the assembly of the progress
  instance, which found the fields above too weak for four of its arguments):
  * `region`: which warps are at the instructions of the three tile loops. The time table
    orders the load leader's, the compute warps' and the store leader's code of one tile by
    instruction index; that is an order of the THREADS only if a compute thread is never at
    an instruction of the store leader's loop, and so on.
  * `collAt`: a collective state is at a collective position of the thread's own warp (warp 0
    alone is at the elections 61 and 93, the load warp alone at 32). Without it the count
    `collOf` does not order a lane at such a position against the other lanes of its warp.
  * `pollStage`: a poll of a "full" barrier (the compute threads' poll of `loadFull`, the
    store leader's of `storeFull`) is inside a tile and polls that tile's stage. `poll` bounds
    the successful polls by the uses of the polled stage in the earlier tiles; only when the
    current tile uses that stage does "the producer has delivered no more than that" put the
    producer at this tile or an earlier one.
  * `arrState`: once past its third `bar.sync 0` the load leader has arrived on the state
    barrier and issued the 16 loads of the initial state: a thread whose poll of the state
    barrier fails then waits for an unfinished load, or for a load leader that is earlier.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Progress

open PTX PTX.V5.Progress PTX.PCC PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Protocol

noncomputable section

/-- **What the reference layer exports for progress and termination**, for one execution. -/
structure RefProgress (L : Launch) (mem0 : Mem0) (X : Execution) (I : Nums) : Prop where
  /-- The machines follow the execution. -/
  tracked : Frame.Tracked (Thread.code L) X
  -- The tile index.
  /-- The tile index is at most the tile count. -/
  tile_le : ∀ {g k : Nat} {d : Thread.D}, g < L.threads →
    Frame.stateAt (Thread.code L) X g k = some (some d) → I.tile g d ≤ I.tiles g
  /-- It is 0 in the startup. -/
  tile_start : ∀ {g k : Nat} {d : Thread.D}, g < L.threads →
    Frame.stateAt (Thread.code L) X g k = some (some d) → d.site.pc ≤ 1402 → I.tile g d = 0
  /-- It is the tile count in the epilogue. -/
  tile_end : ∀ {g k : Nat} {d : Thread.D}, g < L.threads →
    Frame.stateAt (Thread.code L) X g k = some (some d) → 3113 ≤ d.site.pc →
    I.tile g d = I.tiles g
  /-- A thread at a matrix event is a compute thread inside a tile. -/
  tile_matrix : ∀ {g k : Nat} {d : Thread.D}, g < L.threads →
    Frame.stateAt (Thread.code L) X g k = some (some d) → siteCls d.site = .matrix →
    g % L.block < 128 ∧ I.tile g d < I.tiles g
  -- The ledgers: counts of the thread's earlier events.
  /-- Its `bar.sync 0`. -/
  bar0 : ∀ {g k : Nat} {d : Thread.D}, g < L.threads →
    Frame.stateAt (Thread.code L) X g k = some (some d) →
    ((X.tr g).take k).countP (Execution.isBarId 0) = bar0Of d.site.pc
  /-- The named barriers of a compute thread. -/
  bar8 : ∀ {g k : Nat} {d : Thread.D}, g < L.threads →
    Frame.stateAt (Thread.code L) X g k = some (some d) → g % L.block < 128 →
    ((X.tr g).take k).countP (Execution.isBarId 8) = bar8Of d.site.pc (I.tile g d)
  /-- Its shuffles and elections. -/
  coll : ∀ {g k : Nat} {d : Thread.D}, g < L.threads →
    Frame.stateAt (Thread.code L) X g k = some (some d) →
    ((X.tr g).take k).countP isWarpColl = collOf (g % L.block / 32) d.site.pc
  /-- The matrix events of a compute thread: 182 per finished tile, and those of the current
  one. -/
  matrix : ∀ {g k : Nat} {d : Thread.D}, g < L.threads →
    Frame.stateAt (Thread.code L) X g k = some (some d) → g % L.block < 128 →
    ((X.tr g).take k).countP isMatrix = 182 * I.tile g d + matBefore d.site
  /-- A compute thread has arrived on the "empty" barrier of a load stage once per earlier tile
  of that stage. -/
  arrLoadEmpty : ∀ {g k : Nat} {d : Thread.D}, g < L.threads →
    Frame.stateAt (Thread.code L) X g k = some (some d) → g % L.block < 128 → ∀ s : Fin 3,
    uses 3 (I.tile g d) s.val ≤
      arrivals ((Bar.loadEmpty s).loc L (g / L.block)) ((X.tr g).take k)
  /-- A compute thread has arrived on the "full" barrier of a store stage once per earlier tile
  of that stage. -/
  arrStoreFull : ∀ {g k : Nat} {d : Thread.D}, g < L.threads →
    Frame.stateAt (Thread.code L) X g k = some (some d) → g % L.block < 128 → ∀ o : Fin 2,
    uses 2 (I.tile g d) o.val ≤
      arrivals ((Bar.storeFull o).loc L (g / L.block)) ((X.tr g).take k)
  /-- The load leader has made its arrival and issued its 70 loads for every earlier tile of a
  load stage. -/
  arrLoadFull : ∀ {g k : Nat} {d : Thread.D}, g < L.threads →
    Frame.stateAt (Thread.code L) X g k = some (some d) → g = loadLeader L (g / L.block) →
    ∀ s : Fin 3,
    uses 3 (I.tile g d) s.val ≤
        arrivals ((Bar.loadFull s).loc L (g / L.block)) ((X.tr g).take k) ∧
      70 * uses 3 (I.tile g d) s.val ≤
        ((X.tr g).take k).countP (issuesTo ((Bar.loadFull s).loc L (g / L.block)))
  /-- The store leader has arrived on the "empty" barrier of a store stage once per earlier
  tile of that stage. -/
  arrStoreEmpty : ∀ {g k : Nat} {d : Thread.D}, g < L.threads →
    Frame.stateAt (Thread.code L) X g k = some (some d) → g = storeLeader L (g / L.block) →
    ∀ o : Fin 2,
    uses 2 (I.tile g d) o.val ≤
      arrivals ((Bar.storeEmpty o).loc L (g / L.block)) ((X.tr g).take k)
  -- Single events.
  /-- A barrier event is made at sub-step 0 and leads to a later instruction, at a tile index
  that is not smaller. (The tile index may grow across a barrier: a lane of the load or the
  store warp that is not its leader goes from the `bar.sync 0` at 1402, tile index 0, directly
  to the one at 3113, where the tile index is the tile count.) -/
  barStep : ∀ {g k pc id : Nat} {cnt : Option Nat} {m : BarMode} {d d' : Thread.D},
    g < L.threads → Frame.stateAt (Thread.code L) X g k = some (some d) →
    X.get (g, k) = some ⟨pc, .bar id cnt m⟩ →
    Frame.stateAt (Thread.code L) X g (k + 1) = some (some d') →
    d.site.sub = 0 ∧ d.site.pc < d'.site.pc ∧ I.tile g d ≤ I.tile g d'
  /-- The exit is at the last instruction. -/
  exitAt : ∀ {g k pc : Nat} {d : Thread.D}, g < L.threads →
    Frame.stateAt (Thread.code L) X g k = some (some d) → X.get (g, k) = some ⟨pc, .exit⟩ →
    d.site.pc = 3835
  /-- **A poll state**: it polls one mbarrier `b` of the thread's block; the thread is a poller
  of `b`; it has made at most `roundOf b` successful polls of it; in the startup `b` is the
  state barrier; and every wait event the state fires is on `b`, with the parity of the
  thread's successful polls of `b` plus the barrier's offset. -/
  poll : ∀ {g k : Nat} {d : Thread.D}, g < L.threads →
    Frame.stateAt (Thread.code L) X g k = some (some d) → siteCls d.site = .poll →
    ∃ b : Bar, pollerOf L (g / L.block) b g ∧
      okPolls (b.loc L (g / L.block)) ((X.tr g).take k) ≤ roundOf b (I.tile g d) ∧
      (d.site.pc ≤ 1402 → b = .state) ∧
      ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState},
        (Thread.code L g).AtD d t → kernel.code[d.site.pc]? = some ins →
        Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o →
        ∀ l q ok acq sc, e.kind = .wait l q ok acq sc →
          l = b.loc L (g / L.block) ∧
            q % 2 = (okPolls l ((X.tr g).take k) + b.delta) % 2
  -- Whole-warp events: the library's facts that are not counts.
  /-- `Sched.WarpCollRel.shape`. -/
  collShape : ∃ F : Nat × Nat → Nat → Nat × CollShape,
    (∀ c n, (F c n).2.Full) ∧
    (∀ {g k : Nat} {e : Event} {d : Thread.D}, g < L.threads →
      Frame.stateAt (Thread.code L) X g k = some (some d) → X.get (g, k) = some e →
      isWarpColl e = true →
      kindShape e.kind = some (F (wkey L g) (((X.tr g).take k).countP isWarpColl)).2) ∧
    (∀ {g : Nat} {d : Thread.D} {t : TState} {m : Tmpl}, g < L.threads →
      Frame.stateAt (Thread.code L) X g (X.tr g).length = some (some d) →
      siteCls d.site = .coll → (Thread.code L g).AtD d t → (Thread.code L g).inv d →
      out kernel Assumptions.all L g t = .ev m → (∃ f, m = .ub f) ∨
        (t.pc = (F (wkey L g) ((X.tr g).countP isWarpColl)).1 ∧
          tmplShape m = some (F (wkey L g) ((X.tr g).countP isWarpColl)).2))
  /-- `CollLead.kind`: the template at a collective state is a shuffle or an election. -/
  collKind : ∀ {g : Nat} {d : Thread.D} {t : TState} {m : Tmpl} {s : CollShape},
    g < L.threads → Frame.stateAt (Thread.code L) X g (X.tr g).length = some (some d) →
    siteCls d.site = .coll → (Thread.code L g).AtD d t → (Thread.code L g).inv d →
    out kernel Assumptions.all L g t = .ev m → tmplShape m = some s → s.tag ≤ 1
  /-- `Sched.WarpCollRel.dead`: a pending thread whose machine has stopped is released (the
  machine stops only after an event that never blocks). -/
  deadReleased : ∀ {g : Nat}, Frame.Pending L X g →
    Frame.stateAt (Thread.code L) X g (X.tr g).length = none → Step.Released L X g
  /-- `Sched.MatrixFacts.shape`, with the matrix instructions of the code as the table. -/
  matrixShape : ∀ {g : Nat} {d : Thread.D} {t : TState} {m : Tmpl}, g < L.threads →
    Frame.stateAt (Thread.code L) X g (X.tr g).length = some (some d) →
    siteCls d.site = .matrix → (Thread.code L g).AtD d t →
    out kernel Assumptions.all L g t = .ev m → (∃ f, m = .ub f) ∨
      ∃ pc op own k, Proof.Top.matrixSites[(X.tr g).countP isMatrix % 182]? = some (pc, op) ∧
        t.pc = pc ∧ m = .matrix op own k
  /-- The event before a matrix event never blocks. -/
  matrixPrev : ∀ {g : Nat} {d : Thread.D}, g < L.threads →
    Frame.stateAt (Thread.code L) X g (X.tr g).length = some (some d) →
    siteCls d.site = .matrix → ∀ q, X.get (g, (X.tr g).length - 1) = some q →
    Unblocking q.kind
  -- Termination.
  /-- Every step of a followed thread lowers the counted events left by the event's count. -/
  left_dec : ∀ {g k : Nat} {d d' : Thread.D} {e : Event}, g < L.threads →
    (X.tr g)[k]? = some e → Frame.stateAt (Thread.code L) X g k = some (some d) →
    Thread.next L g d e = some (some d') →
    I.left g d' + (if e.counts then 1 else 0) ≤ I.left g d
  -- Added last (see the header): where the roles are, and two facts about polls.
  /-- **Who is inside which tile loop**: a thread at an instruction of the load leader's loop
  (1403 to 2105) is of the load warp, at one of the compute loop (2106 to 2944) a compute
  thread, at one of the store leader's loop (2945 to 3112) of the store warp. -/
  region : ∀ {g k : Nat} {d : Thread.D}, g < L.threads →
    Frame.stateAt (Thread.code L) X g k = some (some d) →
    (1402 < d.site.pc → d.site.pc ≤ 2105 → 128 ≤ g % L.block ∧ g % L.block < 160) ∧
    (2105 < d.site.pc → d.site.pc ≤ 2944 → g % L.block < 128) ∧
    (2944 < d.site.pc → d.site.pc ≤ 3112 → 160 ≤ g % L.block)
  /-- **A collective state is at a collective position of the thread's warp** (`collPcs`). -/
  collAt : ∀ {g k : Nat} {d : Thread.D}, g < L.threads →
    Frame.stateAt (Thread.code L) X g k = some (some d) → siteCls d.site = .coll →
    d.site.pc ∈ collPcs (g % L.block / 32)
  /-- **A poll of a "full" barrier is inside a tile and polls the tile's stage**: a wait event
  that a poll state fires on `loadFull s` (a compute thread's) has `s` = the tile index modulo
  3, one on `storeFull s` (the store leader's) has `s` = the tile index modulo 2, and in both
  cases the tile index is below the tile count. -/
  pollStage : ∀ {g k : Nat} {d : Thread.D}, g < L.threads →
    Frame.stateAt (Thread.code L) X g k = some (some d) → siteCls d.site = .poll →
    ∀ {t : TState} {ins : Instr} {e : Event} {o : Option TState},
      (Thread.code L g).AtD d t → kernel.code[d.site.pc]? = some ins →
      Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o →
      ∀ q ok acq sc,
        (∀ s : Fin 3, e.kind = .wait ((Bar.loadFull s).loc L (g / L.block)) q ok acq sc →
          s.val = I.tile g d % 3 ∧ I.tile g d < I.tiles g) ∧
        (∀ s : Fin 2, e.kind = .wait ((Bar.storeFull s).loc L (g / L.block)) q ok acq sc →
          s.val = I.tile g d % 2 ∧ I.tile g d < I.tiles g)
  /-- **The load leader past its third `bar.sync 0`** (instruction 379) has arrived on the state
  barrier and issued the 16 loads of the initial state. -/
  arrState : ∀ {g k : Nat} {d : Thread.D}, g < L.threads →
    Frame.stateAt (Thread.code L) X g k = some (some d) → g = loadLeader L (g / L.block) →
    379 < d.site.pc →
    1 ≤ arrivals (Bar.state.loc L (g / L.block)) ((X.tr g).take k) ∧
      16 ≤ ((X.tr g).take k).countP (issuesTo (Bar.state.loc L (g / L.block)))

end

end PTX.Kernels.FlashKdaFwd.Proof.Progress

end

end

section

public section

/-!
# Static facts about the sites of the thread machine, for the progress instance

Facts that hold of every site (`Thread.Site`: an event site of the program, or the second event
of an `ldmatrix` / `stmatrix`, or a later element of the vector load), read off the generated
tables. None of them mentions an execution.

* `base`, `base_kind_of_pc`: two sites at one instruction are events of that one instruction.
  `base s` is the site of the instruction's first event; the kind of the instruction at a
  position is a function of the position (`Ref.site_kind`, an evaluated scan of the program),
  so two sites with one instruction index have first-event sites of one kind. Every "which
  sites share this position" question below is answered by this, without a search.
* `sub_le`: a sub-step is at most 3.
* `siteCls_kind`: the class of a site (`siteCls`, `Defs.lean`) is a function of its kind.
* Barriers: `sub_of_bar_pc` (a site at the position of a `bar.sync` is that barrier, at
  sub-step 0).
* Shuffles and elections: `coll_pc` (their positions are `collAll`), `coll_of_pc` (a site at
  such a position is a shuffle or an election), `collOf_lt_length` (a thread at such a position
  has collectives left), `pc_le_of_collOf` (fewer collectives made means an earlier position).
* Matrix events: `matrix_pc` (the site of a matrix event is at one of the 182 matrix
  instructions `Top.matrixSites`, all of them in the compute loop before the named barrier),
  `matBefore_lt` (fewer than 182 matrix events of the tile precede it), `mat_order` (**the
  count `matBefore` orders the positions**: a site of the tile loops with at most as many
  matrix events as a matrix site is at an earlier instruction, or at the same instruction and
  then at the matrix event itself or at the row read before it).
* `matOp_laneClosed`: every matrix instruction of the program has results that read the 32
  lanes only.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Progress

open PTX PTX.V5.Progress PTX.PCC PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Protocol
open PTX.Kernels.FlashKdaFwd.Proof.Thread (Site)
open PTX.Kernels.FlashKdaFwd.Proof.Ref (SiteKind)

/-! ### Sites at one instruction -/

/-- The kind of the first event of the instruction whose event has kind `κ`. -/
@[expose]
def baseKind : SiteKind → SiteKind
  | .matrixLoadMx => .matrixLoad
  | .matrixStoreWr => .matrixStore
  | .loadEl1 | .loadEl2 | .loadEl3 => .load
  | κ => κ

/-- The site of the first event of the instruction of a site. -/
@[expose]
def base : Site → Site
  | .matrixLoadMx j _ => .matrixLoad j
  | .matrixStoreWr j _ => .matrixStore j
  | .loadEl1 _ _ | .loadEl2 _ _ _ | .loadEl3 _ _ _ _ => .load 177
  | s => s

theorem base_pc (s : Site) : (base s).pc = s.pc := by
  cases s <;> first | rfl | exact (Ref.loadEl_pc _).symm

theorem base_sub (s : Site) : (base s).sub = 0 := by cases s <;> rfl

theorem base_kind (s : Site) : (base s).kind = baseKind s.kind := by cases s <;> rfl

/-- **Two sites at one instruction are events of one instruction**: their first-event kinds
agree. -/
theorem base_kind_of_pc {s s' : Site} (h : s.pc = s'.pc) :
    baseKind s.kind = baseKind s'.kind := by
  have h1 := Ref.site_kind (base s)
  have h2 := Ref.site_kind (base s')
  rw [base_sub, base_pc, base_kind] at h1 h2
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-- A sub-step is at most 3. -/
theorem sub_le (s : Site) : s.sub ≤ 3 := by
  cases s <;> simp [Site.sub]

/-- The sub-step of a site by its kind. -/
@[expose]
def kindSub : SiteKind → Nat
  | .matrixLoadMx | .matrixStoreWr | .loadEl1 => 1
  | .loadEl2 => 2
  | .loadEl3 => 3
  | _ => 0

theorem sub_kind (s : Site) : s.sub = kindSub s.kind := by cases s <;> rfl

/-- The class of an event by the kind of its site. -/
@[expose]
def kindCls : SiteKind → Cls
  | .elect | .shfl => .coll
  | .mbarWait => .poll
  | .warpMma | .matrixMove | .matrixStore | .matrixLoadMx => .matrix
  | _ => .free

/-- The class of a site is a function of its kind. -/
theorem siteCls_kind (s : Site) : siteCls s = kindCls s.kind := by cases s <;> rfl

/-! ### Barriers -/

/-- Every position of a `bar.sync` is the position of a barrier site. -/
theorem bar_pc_site : ∀ p ∈ bar0Pcs ++ [2913], ∃ j : Fin 10, (Site.bar j).pc = p := by
  decide +kernel

/-- **A site at the position of a `bar.sync` is at sub-step 0.** -/
theorem sub_of_bar_pc {s : Site} (h : s.pc ∈ bar0Pcs ∨ s.pc = 2913) : s.sub = 0 := by
  obtain ⟨j, hj⟩ := bar_pc_site s.pc (by
    rcases h with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (by simp [h]))
  have hk := base_kind_of_pc hj.symm
  rw [sub_kind]
  revert hk
  cases s.kind <;> intro hk <;> first | rfl | cases hk

/-! ### Shuffles and elections -/

/-- The positions of the eight shuffles and elections of the program. -/
@[expose]
def collAll : List Nat := [32, 48, 52, 55, 61, 87, 93, 312]

theorem elect_pc : ∀ j : Fin 5, (Site.elect j).pc ∈ collAll := by decide +kernel

theorem shfl_pc : ∀ j : Fin 3, (Site.shfl j).pc ∈ collAll := by decide +kernel

/-- A shuffle or an election is at one of the eight positions, at sub-step 0. -/
theorem coll_pc {s : Site} (h : siteCls s = .coll) : s.pc ∈ collAll ∧ s.sub = 0 := by
  cases s <;> first | exact ⟨elect_pc _, rfl⟩ | exact ⟨shfl_pc _, rfl⟩ | cases h

theorem collAll_site : ∀ p ∈ collAll,
    (∃ j : Fin 5, (Site.elect j).pc = p) ∨ ∃ j : Fin 3, (Site.shfl j).pc = p := by
  decide +kernel

/-- **A site at the position of a shuffle or an election is one.** -/
theorem coll_of_pc {s : Site} (h : s.pc ∈ collAll) : siteCls s = .coll := by
  rw [siteCls_kind]
  rcases collAll_site s.pc h with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hk := base_kind_of_pc hj.symm
    revert hk
    cases s.kind <;> intro hk <;> first | rfl | cases hk
  · have hk := base_kind_of_pc hj.symm
    revert hk
    cases s.kind <;> intro hk <;> first | rfl | cases hk

/-- The positions of a warp's collectives are among the eight. -/
theorem collPcs_sub (w : Nat) : ∀ p ∈ collPcs w, p ∈ collAll := by
  unfold collPcs
  split_ifs <;> decide

/-- A thread at one of the eight positions has collectives left: the last collective of every
warp is the election at 312. -/
theorem collOf_lt_length {w pc : Nat} (h : pc ∈ collAll) : collOf w pc < (collPcs w).length := by
  have h312 : pc ≤ 312 := by
    revert pc
    decide
  unfold collOf collPcs
  split_ifs <;>
    exact List.length_filter_lt_length_iff_exists.mpr ⟨312, by simp, by simpa using h312⟩

/-- At the exit a thread has made all the collectives of its warp. -/
theorem collOf_exit (w : Nat) : collOf w 3835 = (collPcs w).length := by
  unfold collOf collPcs
  split_ifs <;> rfl

/-- In a list of positions, the count of those below a member is below the count of those
below a later position. -/
theorem filter_lt_succ_le {l : List Nat} {p p' : Nat} (hp : p ∈ l) (h : p < p') :
    (l.filter (· < p)).length + 1 ≤ (l.filter (· < p')).length := by
  induction l with
  | nil => cases hp
  | cons a l ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hp with rfl | hm
    · have h1 : ¬ p < p := Nat.lt_irrefl _
      have hsub : (l.filter (· < p)).length ≤ (l.filter (· < p')).length := by
        refine (List.Sublist.length_le ?_)
        exact List.monotone_filter_right _ fun x hx => by
          simp only [decide_eq_true_eq] at hx ⊢
          omega
      simp only [decide_eq_true_eq, h1, ite_false, h, ite_true, List.length_cons]
      omega
    · have ih := ih hm
      by_cases ha : a < p
      · have ha' : a < p' := by omega
        simp only [decide_eq_true_eq, ha, ha', ite_true, List.length_cons]
        omega
      · by_cases ha' : a < p'
        · simp only [decide_eq_true_eq, ha, ha', ite_true, ite_false, List.length_cons]
          omega
        · simp only [decide_eq_true_eq, ha, ha', ite_false]
          exact ih

/-- **Fewer collectives made means an earlier position**: a thread of warp `w` that has made at
most as many collectives as one at a collective position of `w` is at or before it. -/
theorem pc_le_of_collOf {w pc pc' : Nat} (hp : pc ∈ collPcs w)
    (h : collOf w pc' ≤ collOf w pc) : pc' ≤ pc := by
  by_contra hlt
  have := filter_lt_succ_le hp (Nat.lt_of_not_le hlt)
  unfold collOf at h
  omega

/-! ### Matrix instructions -/

/-- The position of every matrix instruction is in the compute loop before the named barrier,
and its results read the 32 lanes only. -/
theorem matrixSites_all : Top.matrixSites.all (fun e =>
    decide (2106 ≤ e.1) && decide (e.1 ≤ 2912) && decide e.2.LaneClosed) = true := by
  decide +kernel

/-- The operation of the `n`-th matrix instruction of the tile body (any operation for an
index out of range). -/
@[expose]
def matOp (n : Nat) : Nat × MatrixOp := Top.matrixSites.getD n (0, .transpose)

/-- Every matrix instruction of the program has results that read the 32 lanes only. -/
theorem matOp_laneClosed (n : Nat) : (matOp n).2.LaneClosed := by
  unfold matOp
  rw [List.getD_eq_getElem?_getD]
  cases h : Top.matrixSites[n]? with
  | none => trivial
  | some e =>
    have := List.all_eq_true.mp matrixSites_all e (List.mem_of_getElem? h)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- An instruction whose event is a matrix event is a warp matrix instruction. -/
theorem op_of_matrix_kind {sub : Nat} {op : Op} {κ : SiteKind}
    (hκ : Ref.opKind sub op = some κ) (h : kindCls κ = .matrix) : ∃ i, op = .matrix i := by
  cases op
  case matrix i => exact ⟨i, rfl⟩
  case fence f =>
    exfalso
    cases f with
    | thread _ _ => cases hκ
    | proxy _ _ _ => cases hκ; cases h
  all_goals
    exfalso
    simp only [Ref.opKind] at hκ
    first
      | (cases hκ <;> cases h)
      | (split at hκ <;> first
          | (cases hκ <;> cases h)
          | (cases hκ; split at h <;> cases h))

/-- **The site of a matrix event is at a matrix instruction.** -/
theorem matrix_pc {s : Site} (h : siteCls s = .matrix) :
    ∃ op, (s.pc, op) ∈ Top.matrixSites := by
  have hk := Ref.site_kind s
  unfold Ref.kindAt at hk
  cases hc : kernel.code[s.pc]? with
  | none => rw [hc] at hk; cases hk
  | some ins =>
    rw [hc, Option.bind_some] at hk
    rw [siteCls_kind] at h
    obtain ⟨i, hi⟩ := op_of_matrix_kind hk h
    refine ⟨i.op, ?_⟩
    unfold Top.matrixSites
    refine List.mem_filterMap.mpr ⟨(ins, s.pc), List.mem_zipIdx_iff_getElem?.mpr hc, ?_⟩
    simp only [hi]

/-- A matrix site is in the compute loop, before the named barrier. -/
theorem matrix_pc_range {s : Site} (h : siteCls s = .matrix) : 2106 ≤ s.pc ∧ s.pc ≤ 2912 := by
  obtain ⟨op, hm⟩ := matrix_pc h
  have := List.all_eq_true.mp matrixSites_all _ hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2⟩

/-- The matrix events of the tile before a site of the tile loops: the matrix instructions
below it, and its own at the row write of an `stmatrix`. -/
theorem matBefore_eq {s : Site} (h : s.pc ≤ 3112) :
    matBefore s = (Top.matrixSites.filter (fun e => e.1 < s.pc)).length +
      (if s.kind = .matrixStoreWr then 1 else 0) := by
  unfold matBefore
  rw [ite_eq_right (by omega)]
  cases s <;> rfl

/-- The count of the entries of a list of pairs below a first component that is in the list is
below the count for a larger bound. -/
theorem filter_fst_lt_succ_le {α : Type} {l : List (Nat × α)} {p p' : Nat} {a : α}
    (hp : (p, a) ∈ l) (h : p < p') :
    (l.filter (fun e => e.1 < p)).length + 1 ≤ (l.filter (fun e => e.1 < p')).length := by
  have h1 := filter_lt_succ_le (l := l.map (·.1)) (List.mem_map.mpr ⟨_, hp, rfl⟩) h
  simpa [List.filter_map, Function.comp_def] using h1

/-- **Fewer than 182 matrix events of the tile precede a matrix event.** -/
theorem matBefore_lt {s : Site} (h : siteCls s = .matrix) : matBefore s < 182 := by
  obtain ⟨op, hm⟩ := matrix_pc h
  have hr := matrix_pc_range h
  rw [matBefore_eq (by omega), ← Top.matrixSites_length]
  have hk : s.kind ≠ .matrixStoreWr := by
    intro hk
    rw [siteCls_kind, hk] at h
    cases h
  rw [ite_eq_right hk, Nat.add_zero]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨_, hm, by simp⟩

/-- Two matrix events at one instruction are preceded by the same matrix events. -/
theorem matBefore_eq_of_pc {s s' : Site} (hs : siteCls s = .matrix)
    (hs' : siteCls s' = .matrix) (h : s'.pc = s.pc) : matBefore s' = matBefore s := by
  have hr := matrix_pc_range hs
  have hk : ∀ {u : Site}, siteCls u = .matrix → u.kind ≠ .matrixStoreWr := by
    intro u hu hk
    rw [siteCls_kind, hk] at hu
    cases hu
  rw [matBefore_eq (by omega), matBefore_eq (by omega), ite_eq_right (hk hs),
    ite_eq_right (hk hs'), h]

/-- The sites that share the instruction of a matrix event: the matrix event itself, the row
write after it (of an `stmatrix`), or the row read before it (of an `ldmatrix`). -/
theorem kind_at_matrix {κ κ' : SiteKind} (h : kindCls κ = .matrix)
    (hb : baseKind κ' = baseKind κ) :
    kindCls κ' = .matrix ∨ κ' = .matrixStoreWr ∨ (κ' = .matrixLoad ∧ κ = .matrixLoadMx) := by
  cases κ <;> first | exact absurd h (by decide) | (cases κ' <;> revert hb <;> decide)

/-- **The count `matBefore` orders the positions.** A site of the startup or of the tile loops
with at most as many matrix events of the tile as a matrix site is at an earlier instruction,
or at the same instruction, and then it is that matrix event or the row read before it. -/
theorem mat_order {s s' : Site} (hs : siteCls s = .matrix) (hpc : s'.pc ≤ 3112)
    (hle : matBefore s' ≤ matBefore s) :
    s'.pc < s.pc ∨ (s'.pc = s.pc ∧ (siteCls s' = .matrix ∨ s'.sub < s.sub)) := by
  obtain ⟨op, hm⟩ := matrix_pc hs
  have hr := matrix_pc_range hs
  have hk : s.kind ≠ .matrixStoreWr := by
    intro hk
    rw [siteCls_kind, hk] at hs
    cases hs
  rw [matBefore_eq hpc, matBefore_eq (by omega), ite_eq_right hk, Nat.add_zero] at hle
  rcases Nat.lt_trichotomy s'.pc s.pc with hlt | heq | hgt
  · exact .inl hlt
  · refine .inr ⟨heq, ?_⟩
    rw [siteCls_kind] at hs ⊢
    rcases kind_at_matrix hs (base_kind_of_pc heq) with h | h | ⟨h1, h2⟩
    · exact .inl h
    · rw [ite_eq_left h, heq] at hle
      omega
    · refine .inr ?_
      rw [sub_kind, sub_kind, h1, h2]
      decide
  · have := filter_fst_lt_succ_le hm hgt
    omega

end PTX.Kernels.FlashKdaFwd.Proof.Progress

end
end

section

public section

/-!
# The progress instance: the time table's arithmetic and the premises proved so far

* The arithmetic of the time table (`timeAt`, `Defs.lean`) on abstract positions:
  `timeAt_start_lt` (a startup position is before the first slot), `timeAt_pipe` (a position
  of the tile loops lies in the slot of its tile), `timeAt_end_ge` (an epilogue position is
  after every slot), `timeAt_lt_of_pc_lt` (within one tile a later instruction is later, from
  sub-step 0), `timeAt_lt_of_pc_lt_of_tile_le` (the same when the tile index does not
  decrease: the state after a barrier event), `timeAt_lt_of_tile_lt` (a position of the tile
  loops at an earlier tile is before every position of a later tile's slot).
* Static premises of the dispatcher (`Premises2`, `Dispatch.lean`), for every state of the
  machine: `prem_started`, `prem_pollShape`, `prem_pollTime`, `prem_pollOp`, `wkey_eq`
  (`keyWarp`), `prem_block32`.
* Premises from the contract `RefProgress` (`Contract.lean`): `prem_barAfter`; from the
  protocol layer's facts: `prem_barGroup`.
* `terminates_of_ref`: the termination bound from the contract's `left_dec` and a bound on the
  counted events left at the first states.

The remaining premises are derived in `Free.lean` (`freeTmpl`), `Lag.lean` (`barLag`, `coll`,
`matrix`) and `Poll.lean` (`pollState`, `pollBlk`); `Assembly.lean` puts them together.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Progress

open PTX PTX.V5.Progress PTX.PCC PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Protocol

noncomputable section

/-! ### The arithmetic of the time table -/

/-- A startup position is before the first slot. -/
theorem timeAt_start_lt {T t pc sub : Nat} (h : pc ≤ 1402) (hs : sub ≤ 3) :
    timeAt T t pc sub < slot := by
  unfold timeAt slot
  split_ifs
  omega

/-- A position of the tile loops lies in the slot of its tile. -/
theorem timeAt_pipe {T t pc sub : Nat} (h1 : 1402 < pc) (h2 : pc ≤ 3112) (hs : sub ≤ 3)
    (ht : t ≤ T) :
    slot * (t + 1) ≤ timeAt T t pc sub ∧ timeAt T t pc sub < slot * (t + 2) := by
  have hmin : min t T = t := Nat.min_eq_left ht
  unfold timeAt band slot
  rw [hmin]
  split_ifs <;> omega

/-- An epilogue position is after every slot. -/
theorem timeAt_end_ge {T t pc sub : Nat} (h : 3113 ≤ pc) :
    slot * (T + 2) ≤ timeAt T t pc sub := by
  unfold timeAt
  split_ifs <;> omega

/-- Within one tile a later instruction is later, from sub-step 0. -/
theorem timeAt_lt_of_pc_lt {T t pc pc' sub' : Nat} (h : pc < pc') :
    timeAt T t pc 0 < timeAt T t pc' sub' := by
  unfold timeAt band slot
  have hm : min t T ≤ T := Nat.min_le_right _ _
  generalize min t T = m at hm
  split_ifs <;> omega

/-- A later instruction at the same tile or a later one is later, from sub-step 0: what the
state after a barrier event needs. -/
theorem timeAt_lt_of_pc_lt_of_tile_le {T t t' pc pc' sub' : Nat} (h : pc < pc') (ht : t ≤ t')
    (ht' : t' ≤ T) : timeAt T t pc 0 < timeAt T t' pc' sub' := by
  unfold timeAt band slot
  rw [Nat.min_eq_left (by omega : t ≤ T), Nat.min_eq_left ht']
  split_ifs <;> omega

/-- A position of the tile loops or of the startup at an earlier tile is before the slot of a
later tile. -/
theorem timeAt_lt_of_tile_lt {T t t' pc sub : Nat} (h2 : pc ≤ 3112) (hs : sub ≤ 3)
    (ht : t < t') (ht' : t' ≤ T) : timeAt T t pc sub + 1 < slot * (t' + 1) := by
  by_cases h1 : pc ≤ 1402
  · have h4 := timeAt_start_lt (T := T) (t := t) h1 hs
    have h5 : slot * 2 ≤ slot * (t' + 1) := Nat.mul_le_mul_left _ (by omega)
    unfold slot at h4 h5 ⊢
    omega
  · have h4 := (timeAt_pipe (T := T) (t := t) (sub := sub) (by omega) h2 hs (by omega)).2
    have h3 : slot * (t + 2) ≤ slot * (t' + 1) := Nat.mul_le_mul_left _ (by omega)
    have h5 : timeAt T t pc sub + 1 ≤ slot * (t + 2) := h4
    -- the last position of a slot is not used: the bands end below it
    have h6 : timeAt T t pc sub + 1 ≠ slot * (t + 2) := by
      unfold timeAt band slot
      rw [Nat.min_eq_left (show t ≤ T by omega)]
      split_ifs <;> omega
    omega

/-! ### Static premises -/

variable {L : Launch} {mem0 : Mem0} {X : Execution} {I : Nums}

/-- The first state of a thread is at a warp collective. -/
theorem init_cls (g : Nat) : siteCls (Thread.init L g).site = .coll := by
  simp only [Thread.init, Thread.entry]
  split_ifs <;> rfl

set_option maxRecDepth 100000 in
/-- **`Premises2.started`**: a thread at a free event or at a poll has made an event. -/
theorem prem_started {g : Nat} {d : Thread.D}
    (hσ : Frame.stateAt (Thread.code L) X g (X.tr g).length = some (some d))
    (hc : cls g d = .free ∨ cls g d = .poll) : X.tr g ≠ [] := by
  intro h0
  rw [h0, List.length_nil, Frame.stateAt_zero] at hσ
  have hd : (Thread.code L g).init = d := by
    injection hσ with h
    injection h
  have hi : siteCls (Thread.code L g).init.site = .coll := init_cls (L := L) g
  rw [hd] at hi
  unfold cls at hc
  rw [hi] at hc
  rcases hc with h | h <;> cases h

/-- **`Premises2.pollShape`**: by the definition of `pollEv`. -/
theorem prem_pollShape {g : Nat} {d : Thread.D} {t : TState} {ins : Instr} {e : Event}
    {o : Option TState} (hat : (Thread.code L g).AtD d t)
    (hi : kernel.code[d.site.pc]? = some ins)
    (hf : Fires d.site.pc (eventTmpl Assumptions.all L g t ins.op) e o) : pollEv L g d e :=
  ⟨t, ins, o, hat, hi, hf⟩

/-- A poll site is `mbarWait j`. -/
theorem site_of_poll {s : Thread.Site} (h : siteCls s = .poll) : ∃ j, s = .mbarWait j := by
  cases s <;> first | exact ⟨_, rfl⟩ | cases h

/-- The ten polls are at instruction 384 or later. -/
theorem mbarWait_pc_ge : ∀ j : Fin 10, 384 ≤ (Thread.Site.mbarWait j).pc := by
  decide +kernel

/-- The instruction of every poll site is an acquiring `mbarrier.try_wait`. -/
theorem mbarWait_op : ∀ j : Fin 10,
    ((Decoded.kernel.code[(Thread.Site.mbarWait j).pc]?).all fun ins =>
      isAcquiringWait ins.op) = true := by decide +kernel

/-- **`Premises2.pollTime`**: a poll state is at time 2 or later. -/
theorem prem_pollTime {g : Nat} {d : Thread.D} (hc : cls g d = .poll) : 2 ≤ time I g d := by
  obtain ⟨j, hj⟩ := site_of_poll hc
  have hpc := mbarWait_pc_ge j
  rw [← hj] at hpc
  unfold time timeAt band slot
  split_ifs <;> omega

/-- **`Premises2.pollOp`**: the instruction of a poll state is an acquiring
`mbarrier.try_wait`. -/
theorem prem_pollOp {g : Nat} {d : Thread.D} (hc : cls g d = .poll) (ins : Instr)
    (hi : kernel.code[(Thread.code L g).pc d]? = some ins) : isAcquiringWait ins.op = true := by
  obtain ⟨j, hj⟩ := site_of_poll hc
  have h := mbarWait_op j
  rw [← hj] at h
  have hi' : Decoded.kernel.code[d.site.pc]? = some ins := hi
  rw [hi'] at h
  simpa using h

/-- **`Premises2.block32`**. -/
theorem prem_block32 (hb : L.block = 192) : L.block % 32 = 0 := by rw [hb]

/-! ### Premises from the contract -/

/-- **`Premises2.barAfter`**: after a barrier event the thread is at a later time, or its
machine has stopped. -/
theorem prem_barAfter (R : RefProgress L mem0 X I) {g j pc id : Nat} {cnt : Option Nat}
    {m : BarMode} {d : Thread.D} (hg : g < L.threads)
    (he : X.get (g, j) = some ⟨pc, .bar id cnt m⟩)
    (hσ : Frame.stateAt (Thread.code L) X g j = some (some d)) :
    (∃ d', Frame.stateAt (Thread.code L) X g (j + 1) = some (some d') ∧
        time I g d < time I g d') ∨
      Frame.stateAt (Thread.code L) X g (j + 1) = none := by
  cases h1 : Frame.stateAt (Thread.code L) X g (j + 1) with
  | none => exact .inr rfl
  | some o =>
    cases o with
    | none => exact absurd h1 (R.tracked g _ hg)
    | some d' =>
      obtain ⟨hsub, hpc, htile⟩ := R.barStep hg hσ he h1
      refine .inl ⟨d', rfl, ?_⟩
      unfold time
      rw [hsub]
      exact timeAt_lt_of_pc_lt_of_tile_le hpc htile (R.tile_le hg h1)

/-- **`Premises2.barGroup`**, from the protocol layer's barrier facts. -/
theorem prem_barGroup {T : Nat → Nat} (hB : BarFacts L X T) (hb : L.block = 192)
    {g i pc id : Nat} {cnt : Option Nat} {m : BarMode} (hg : g < L.threads)
    (he : X.get (g, i) = some ⟨pc, .bar id cnt m⟩) :
    ∃ p : Finset Nat, NamedBar.Shape L cnt p id ∧ NamedBar.Sources L X cnt p id ∧
      ∀ w ∈ p, barG id w :=
  Protocol.barGroup hB hb (fun _ hw => .inl ⟨rfl, hw⟩) (fun _ hw => .inr ⟨rfl, hw⟩) hg he

/-! ### Termination -/

set_option maxRecDepth 100000 in
/-- **Termination of the FlashKDA kernel from the reference layer's contract**: the
precondition (it makes the thread machines sound, `Thread.sound`), the contract for every
consistent execution, and at most `n` counted events left at the first state of every
thread. -/
theorem terminates_of_ref {P : Params} {n : Nat} (hpre : Pre P L mem0)
    (hR : ∀ X, Consistent L kernel Assumptions.all mem0 X → RefProgress L mem0 X I)
    (hinit : ∀ g < L.threads, rank I g (Thread.code L g).init ≤ n) :
    BoundGoal kernel Assumptions.all L mem0 :=
  bound_of (C := fun g => Ref.siteMachine (Thread.code L g)) (rank := rank I) (n := n) codeOk
    { sound := fun _ hg => by
        have hs := Thread.sound hpre hg
        exact ⟨hs.start, fun d => ⟨(hs.steps d).site, (hs.steps d).step⟩⟩
      tracked := fun X hX => (hR X hX).tracked
      dec := fun X hX _ hg _ _ _ _ he hσ _ hn => (hR X hX).left_dec hg he hσ hn
      init := hinit }

end

end PTX.Kernels.FlashKdaFwd.Proof.Progress

end

public section

/-!
# The premises about a lane that is behind: `barLag`, `coll`, `matrix`

Three premises of the dispatcher (`Premises2`, `Dispatch.lean`) have the same shape: a thread
`g` is at an event that several threads perform together (a `bar.sync`, a shuffle or an
election, a warp matrix event), and a participant `h` that has made no more events of that
kind than `g` must be at an earlier time (strictly, unless it is at the same event). Each is
proved here from the ledgers of the reference layer's contract (`RefProgress`,
`Contract.lean`: the count of the kind as a function of the position), the static site facts
(`Sites.lean`: the count orders the positions) and the time table's arithmetic.

* More arithmetic of the time table: `timeAt_lt_start`, `timeAt_lt_pc`, `timeAt_lt_tile`,
  `timeAt_le_sub`, `timeAt_lt_sub`.
* `live_of_maximal`: **in a maximal execution a pending thread has a machine state.** A
  pending thread whose machine has stopped is released (`RefProgress.deadReleased`) and then
  performs the undefined behaviour its run has reached, a counted extension. So "the time of
  thread `h`" below is always the time of a state.
* `pending_of_noExit`: a launched thread without an exit event is pending.
* `prem_barLag`: `Premises2.barLag`. For barrier 0 the position of `g`'s arrival is one of
  the nine `bar.sync 0` (the protocol layer's `BarFacts.bar0_pc`), and a thread with no more
  arrivals is at or before it (`bar0`); these positions are in the startup and the epilogue,
  where the time is a function of the position. For the named barrier (2913) the ledger
  `bar8` gives the tile; a compute thread of the same tile is in the compute loop (`region`)
  at or before 2913; one in the epilogue would have made every named barrier, more than `g`.
* `collReleased_of`: **two lanes of a warp at one collective are released together**, the
  library's `WarpCollRel.released`, derived (it is no field of the contract: it needs the
  safety goal). A lane's last event blocks only if it is
  a `bar.sync 0` of the startup (85 or 110, directly before a shuffle or an election); the
  other lane, at the same position, has made the same number of `bar.sync 0`, and its arrival
  of that ordinal is passed or, the lane being released, ready: either way the barrier's
  generation is released (`NamedBar.Sources.ready_released`,
  `Lemmas/Protocol/NamedBarReady.lean`), and an arrival of a released generation is ready.
* `prem_coll`: `CollLead` (`Proof/Progress/Progress.lean`). Shapes and "a stopped machine is
  released" are fields of the contract; `exit` and `lag` come from the ledger `coll`, the
  field `collAt` and `Sites.lean`; `released` is `collReleased_of`.
* `prem_matrix`: the library's `Sched.MatrixFacts`. Shape and "the event before never blocks"
  are fields; `exit` and `lag` come from the ledger `matrix` (182 per finished tile plus
  `matBefore`), `tile_matrix`, and `mat_order`.

`hT` says that the tile count the reference layer chose for a thread is the count of its
block (`Protocol.ctaTiles`): the times of two threads of a block are compared.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Progress

open PTX PTX.V5.Progress PTX.PCC PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Protocol
open PTX.Kernels.FlashKdaFwd.Proof.Thread (Site)

noncomputable section

/-! ### More arithmetic of the time table -/

/-- In the startup a later instruction is later, whatever the tile numbers. -/
theorem timeAt_lt_start {T T' t t' pc pc' sub sub' : Nat} (h : pc < pc') (hpc : pc' ≤ 1402)
    (hs : sub ≤ 3) : timeAt T t pc sub < timeAt T' t' pc' sub' := by
  unfold timeAt
  rw [ite_eq_left (by omega), ite_eq_left hpc]
  omega

/-- A later instruction is later, when the two positions are in one tile if both are in the
tile loops. -/
theorem timeAt_lt_pc {T t t' pc pc' sub sub' : Nat} (h : pc < pc') (hs : sub ≤ 3)
    (ht : 1402 < pc → pc' ≤ 3112 → t = t') : timeAt T t pc sub < timeAt T t' pc' sub' := by
  have hm : min t T ≤ T := Nat.min_le_right _ _
  have hm' : min t' T ≤ T := Nat.min_le_right _ _
  by_cases h1 : 1402 < pc ∧ pc' ≤ 3112
  · obtain rfl := ht h1.1 h1.2
    unfold timeAt band slot
    generalize min t T = m at hm
    split_ifs <;> omega
  · unfold timeAt band slot
    generalize min t T = m at hm
    generalize min t' T = m' at hm'
    split_ifs <;> omega

/-- A position of the startup or of the tile loops at an earlier tile is before every position
of a later tile's slot and before the epilogue. -/
theorem timeAt_lt_tile {T t t' pc pc' sub sub' : Nat} (hpc : pc ≤ 3112) (hs : sub ≤ 3)
    (ht : t < t') (ht' : t' ≤ T) (hpc' : 1402 < pc') :
    timeAt T t pc sub < timeAt T t' pc' sub' := by
  have h1 := timeAt_lt_of_tile_lt (T := T) (pc := pc) (sub := sub) hpc hs ht ht'
  have h2 : slot * (t' + 1) ≤ timeAt T t' pc' sub' := by
    by_cases h3 : pc' ≤ 3112
    · unfold timeAt
      rw [ite_eq_right (by omega), ite_eq_left h3, Nat.min_eq_left ht']
      omega
    · have := timeAt_end_ge (T := T) (t := t') (pc := pc') (sub := sub') (by omega)
      have h4 : slot * (t' + 1) ≤ slot * (T + 2) := Nat.mul_le_mul_left _ (by omega)
      omega
  omega

/-- At one instruction the first event is the earliest; outside the tile loops whatever the
tile numbers. -/
theorem timeAt_le_sub {T t t' pc sub : Nat} (ht : 1402 < pc → pc ≤ 3112 → t = t') :
    timeAt T t pc 0 ≤ timeAt T t' pc sub := by
  by_cases h1 : 1402 < pc ∧ pc ≤ 3112
  · obtain rfl := ht h1.1 h1.2
    unfold timeAt band
    split_ifs <;> omega
  · unfold timeAt
    split_ifs <;> omega

/-- In the compute loop a later sub-step of one instruction is later. -/
theorem timeAt_lt_sub {T t pc sub sub' : Nat} (h1 : 2106 ≤ pc) (h2 : pc ≤ 2944)
    (h : sub < sub') : timeAt T t pc sub < timeAt T t pc sub' := by
  unfold timeAt band
  split_ifs <;> omega

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {I : Nums}

/-! ### Pending threads of a maximal execution -/

/-- A launched thread without an exit event is pending. -/
theorem pending_of_noExit (hX : Consistent L kernel Assumptions.all mem0 X) {h : Nat}
    (hh : h < L.threads) (hne : ∀ k pc, X.get (h, k) ≠ some ⟨pc, .exit⟩) :
    Frame.Pending L X h :=
  ⟨hh, codeOk.notCanceled hX h, fun pc hl => hne _ pc (exit_get hl)⟩

/-- **In a maximal execution a pending thread has a machine state**: were its machine
stopped, the thread would be released and would perform the undefined behaviour it has
reached. -/
theorem live_of_maximal (hsound : ∀ g < L.threads, (Thread.code L g).Sound)
    (hs : SafeGoal kernel Assumptions.all L mem0) (R : RefProgress L mem0 X I)
    (hmax : Maximal L kernel Assumptions.all mem0 X) {h : Nat} (hp : Frame.Pending L X h) :
    ∃ d, Frame.stateAt (Thread.code L) X h (X.tr h).length = some (some d) := by
  have hX := hmax.1
  have hub := safe_noUb (hs.2 X hX)
  cases hσ : Frame.stateAt (Thread.code L) X h (X.tr h).length with
  | none =>
    exfalso
    have hrel := R.deadReleased hp hσ
    obtain ⟨u, hrun⟩ := Frame.run_some hX hub hp
    have hne : X.tr h ≠ [] := by
      rintro hnil
      rw [hnil, List.length_nil, Frame.stateAt_zero] at hσ
      cases hσ
    obtain ⟨Y, hY, hle, hlt⟩ := Step.dead_counted_extension hX hp.1 hne hrel
      (fun _ _ => asmOk.step.snoc hX rfl rfl) hrun (Frame.end_dead hsound hp.1 hrun hσ)
    have := hmax.2 Y hY hle
    omega
  | some o =>
    cases o with
    | none => exact absurd hσ (R.tracked h _ hp.1)
    | some d => exact ⟨d, rfl⟩

/-- The time of a thread with a machine state is the time of the state. -/
theorem threadTime_eq {h : Nat} {d : Thread.D}
    (hσ : Frame.stateAt (Thread.code L) X h (X.tr h).length = some (some d)) :
    threadTime (timed L I) X h = time I h d :=
  V5.Progress.threadTime_of (M := timed L I) hσ

/-- The ledgers at the end of a thread's trace count its whole trace. -/
theorem take_all (X : Execution) (h : Nat) : (X.tr h).take (X.tr h).length = X.tr h :=
  List.take_length

/-! ### `barLag` -/

/-- The positions of `bar.sync 0` are in the startup or in the epilogue. -/
theorem bar0Pcs_range : ∀ p ∈ bar0Pcs, p ≤ 1402 ∨ 3113 ≤ p := by decide

set_option maxRecDepth 100000 in
/-- **`Premises2.barLag`**: a participant lane that has made no more arrivals on the barrier
than thread `g` had made before its arrival has not exited and is no later than `g`'s state at
the arrival. -/
theorem prem_barLag (hpre : Pre P L mem0)
    (hsound : ∀ g < L.threads, (Thread.code L g).Sound)
    (hs : SafeGoal kernel Assumptions.all L mem0)
    (hT : ∀ g, I.tiles g = ctaTiles P (g / L.block)) (R : RefProgress L mem0 X I)
    (F : Facts P L X) (hmax : Maximal L kernel Assumptions.all mem0 X) {g y j pc id : Nat}
    {cnt : Option Nat} {d : Thread.D} (hg : g < L.threads) (hy : y < L.threads)
    (hcta : y / L.block = g / L.block) (hG : barG id (y % L.block / 32))
    (he : X.get (g, j) = some ⟨pc, .bar id cnt .sync⟩)
    (hσ : Frame.stateAt (Thread.code L) X g j = some (some d))
    (hle : (X.tr y).countP (Execution.isBarId id) ≤
      ((X.tr g).take j).countP (Execution.isBarId id)) :
    (∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩) ∧
      threadTime (timed L I) X y ≤ time I g d := by
  have hX := hmax.1
  have hb := hpre.block
  have hpart : id = 8 → y % L.block < 128 := by
    rintro rfl
    rcases hG with ⟨h0, -⟩ | ⟨-, hw⟩
    · cases h0
    · omega
  have hne := barLag_not_exited F.bars hg hy hcta hpart he hle
  refine ⟨hne, ?_⟩
  obtain ⟨dy, hσy⟩ := live_of_maximal hsound hs R hmax (pending_of_noExit hX hy hne)
  rw [threadTime_eq hσy]
  have hpc : pc = d.site.pc := Frame.event_pc hsound hX he hσ
  have hTy : I.tiles y = I.tiles g := by rw [hT, hT, hcta]
  have hsub := sub_le dy.site
  unfold time
  rw [hTy]
  obtain ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl, hgc⟩⟩ := F.bars.shape hg he
  · -- barrier 0: the arrival is at one of the nine positions
    have hpos := F.bars.bar0_pc hg he
    have hcg := R.bar0 hg hσ
    have hcy := R.bar0 hy hσy
    rw [take_all] at hcy
    rw [hcy, hcg] at hle
    have hmem : d.site.pc ∈ bar0Pcs := by
      rw [← hpc]
      exact List.mem_of_getElem? hpos
    have hpcle : dy.site.pc ≤ d.site.pc := by
      by_contra hlt
      have := filter_lt_succ_le hmem (Nat.lt_of_not_le hlt)
      unfold bar0Of at hle
      omega
    have hrange := bar0Pcs_range _ hmem
    rcases Nat.lt_or_eq_of_le hpcle with hlt | heq
    · exact (timeAt_lt_pc hlt hsub (by omega)).le
    · have h0 : dy.site.sub = 0 := sub_of_bar_pc (.inl (heq ▸ hmem))
      rw [h0, heq]
      exact timeAt_le_sub (by omega)
  · -- the named barrier: at 2913, in a tile
    have hyc := hpart rfl
    have hpc8 := F.bars.bar8_pc hg he
    have hd : d.site.pc = 2913 := by rw [← hpc, hpc8]
    have hcg := R.bar8 hg hσ hgc
    have hcy := R.bar8 hy hσy hyc
    rw [take_all] at hcy
    rw [hcy, hcg, hd] at hle
    have hlt : ((X.tr g).take j).countP (Execution.isBarId 8) + 1 ≤
        (X.tr g).countP (Execution.isBarId 8) := by
      have h1 := V5.Core.countP_take_succ (p := Execution.isBarId 8) he
        (by simp [Execution.isBarId])
      have h2 := (List.take_sublist (j + 1) (X.tr g)).countP_le (p := Execution.isBarId 8)
      omega
    have hT8 := F.bars.bar8_le hg hgc
    rw [← hT g] at hT8
    rw [hcg, hd] at hlt
    have htg : I.tile g d < I.tiles g := by
      unfold bar8Of at hlt
      rw [ite_eq_right (by omega)] at hlt
      omega
    have hgle := R.tile_le hg hσ
    unfold bar8Of at hle
    rw [ite_eq_right (by omega : ¬ (2913 < 2913 ∧ 2913 ≤ 2944))] at hle
    rw [hd]
    by_cases h1 : dy.site.pc ≤ 1402
    · exact (timeAt_lt_pc (by omega) hsub (by omega)).le
    by_cases h2 : 3113 ≤ dy.site.pc
    · have hty := R.tile_end hy hσy h2
      rw [ite_eq_right (by omega), hty, hTy] at hle
      omega
    obtain ⟨hr1, -, hr3⟩ := R.region hy hσy
    have h3 : 2105 < dy.site.pc := by
      by_contra h
      have := hr1 (by omega) (by omega)
      omega
    have h4 : dy.site.pc ≤ 2944 := by
      by_contra h
      have := hr3 (by omega) (by omega)
      omega
    by_cases h5 : 2913 < dy.site.pc
    · rw [ite_eq_left ⟨h5, h4⟩] at hle
      exact (timeAt_lt_tile (by omega) hsub (by omega) hgle (by omega)).le
    · rw [ite_eq_right (by omega)] at hle
      rcases Nat.lt_or_eq_of_le hle with hlt' | heq'
      · exact (timeAt_lt_tile (by omega) hsub hlt' hgle (by omega)).le
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt h5) with hlt'' | heq''
        · exact (timeAt_lt_pc hlt'' hsub fun _ _ => heq').le
        · have h0 : dy.site.sub = 0 := sub_of_bar_pc (.inr heq'')
          rw [h0, heq'', heq']
          exact timeAt_le_sub fun _ _ => rfl

/-! ### Shuffles and elections -/

/-- The two bulk-group waits are in the store leader's loop and in the epilogue. -/
theorem bulkWait_pc : ∀ j : Fin 2, 3093 ≤ (Site.bulkWait j).pc := by decide +kernel

/-- A collective position is in the startup, at or before the election at 312. -/
theorem collAll_le : ∀ p ∈ collAll, p ≤ 312 := by decide

set_option maxRecDepth 100000 in
/-- **Two lanes of a warp at one collective are released together** (`WarpCollRel.released`).
`hbar0`, `hcoll`, `hcollAt` are the contract's fields `bar0`, `coll`, `collAt`. -/
theorem collReleased_of (hpre : Pre P L mem0)
    (hsound : ∀ g < L.threads, (Thread.code L g).Sound)
    (hs : SafeGoal kernel Assumptions.all L mem0) (F : Facts P L X)
    (hX : Consistent L kernel Assumptions.all mem0 X)
    (htr : Frame.Tracked (Thread.code L) X)
    (hbar0 : ∀ {g k : Nat} {d : Thread.D}, g < L.threads →
      Frame.stateAt (Thread.code L) X g k = some (some d) →
      ((X.tr g).take k).countP (Execution.isBarId 0) = bar0Of d.site.pc)
    (hcoll : ∀ {g k : Nat} {d : Thread.D}, g < L.threads →
      Frame.stateAt (Thread.code L) X g k = some (some d) →
      ((X.tr g).take k).countP isWarpColl = collOf (g % L.block / 32) d.site.pc)
    (hcollAt : ∀ {g k : Nat} {d : Thread.D}, g < L.threads →
      Frame.stateAt (Thread.code L) X g k = some (some d) → siteCls d.site = .coll →
      d.site.pc ∈ collPcs (g % L.block / 32))
    {g h : Nat} {d d' : Thread.D} (hg : g < L.threads) (hw : SameWarp L g h)
    (hσ : Frame.stateAt (Thread.code L) X g (X.tr g).length = some (some d))
    (hk : siteCls d.site = .coll)
    (hσ' : Frame.stateAt (Thread.code L) X h (X.tr h).length = some (some d'))
    (hk' : siteCls d'.site = .coll)
    (hcnt : (X.tr h).countP isWarpColl = (X.tr g).countP isWarpColl)
    (hrel : Step.Released L X g) : Step.Released L X h := by
  have hb := hpre.block
  have hh := hw.1.2.1
  have hub := safe_noUb (hs.2 X hX)
  refine ⟨fun pc k hq hres => ?_⟩
  -- the state before the last event of `h`, and the positions of the two lanes
  obtain ⟨d0, hd0⟩ := Frame.state_of_noUb hsound hX htr hub hq
  have hpc0 : pc = d0.site.pc := Frame.event_pc hsound hX hq hd0
  have hlen : (X.tr h).length - 1 + 1 = (X.tr h).length := by
    have hq' : (X.tr h)[(X.tr h).length - 1]? = some ⟨pc, k⟩ := hq
    have := (List.getElem?_eq_some_iff.mp hq').1
    omega
  have hcg := hcoll hg hσ
  have hch := hcoll hh hσ'
  rw [take_all] at hcg hch
  have hatg := hcollAt hg hσ hk
  have hath := hcollAt hh hσ' hk'
  have hc0 := hcoll hh hd0
  rw [← hw.2] at hch hath hc0
  have hpceq : d'.site.pc = d.site.pc :=
    Nat.le_antisymm (pc_le_of_collOf hatg (by omega)) (pc_le_of_collOf hath (by omega))
  have h312 := collAll_le _ (collPcs_sub _ _ hath)
  have hmono := (List.take_sublist ((X.tr h).length - 1) (X.tr h)).countP_le (p := isWarpColl)
  have hpc0le : d0.site.pc ≤ d'.site.pc := pc_le_of_collOf hath (by omega)
  cases k with
  | bar id cnt m =>
    obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl, -⟩⟩ := F.bars.shape hh hq
    swap
    · have := F.bars.bar8_pc hh hq
      omega
    -- a `bar.sync 0`: both lanes have made as many, and the generation is released
    have hn := hbar0 hh hd0
    have hsucc := V5.Core.countP_take_succ (p := Execution.isBarId 0) hq
      (by simp [Execution.isBarId])
    rw [hlen, take_all] at hsucc
    have hbh := hbar0 hh hσ'
    have hbg := hbar0 hg hσ
    rw [take_all] at hbh hbg
    rw [hpceq] at hbh
    obtain ⟨j, pcj, hjlt, hbar, hord⟩ := F.bars.nth_bar0 hX (g := g) (k := (X.tr g).length)
      (q := ((X.tr h).take ((X.tr h).length - 1)).countP (Execution.isBarId 0))
      (by rw [take_all]; omega)
    have hrelg : CtaBarrier.Released L.block (X.barriers (g / L.block)) 0
        (((X.tr g).take j).countP (Execution.isBarId 0)) := by
      by_cases hlast : j + 1 < (X.tr g).length
      · exact (F.bars.sources0 hb).passed_released hX (shape0 hb) hbar hlast
      · have hj : j = (X.tr g).length - 1 := by omega
        exact (F.bars.sources0 hb).ready_released hX (shape0 hb) hbar
          (by rw [hj]; exact hrel.ready pcj _ (hj ▸ hbar) rfl)
    unfold bar0Before at hord
    simp only at hord
    rw [hord, hw.1.2.2] at hrelg
    have hkey := (F.bars.sources0 hb).key_of_released hX (shape0 hb) hq hh hrelg
    have hmod : (0 + 16 * ((X.tr h).take ((X.tr h).length - 1)).countP (Execution.isBarId 0))
        % 16 = 0 := by omega
    have hdiv : (0 + 16 * ((X.tr h).take ((X.tr h).length - 1)).countP (Execution.isBarId 0))
        / 16 = ((X.tr h).take ((X.tr h).length - 1)).countP (Execution.isBarId 0) := by omega
    refine NamedBar.ready_of_released hX.ctaBar hq ⟨hkey.1, ⟨none, pc, ?_⟩, hkey.2.2⟩ ?_
    · rw [hmod]
      exact hq
    · unfold CtaBarDone
      rw [hmod, hdiv]
      exact hrelg
  | bulkWait md n =>
    obtain ⟨j, hj⟩ := Ref.bulkWait_site hsound hX hq hd0 rfl
    have := bulkWait_pc j
    rw [← hj] at this
    omega
  | _ => first | exact (codeOk.no_kind hX rfl hq).elim | cases hres

/-- **`Premises2.coll`**: the facts of the warp collectives. -/
theorem prem_coll (hpre : Pre P L mem0) (hsound : ∀ g < L.threads, (Thread.code L g).Sound)
    (hs : SafeGoal kernel Assumptions.all L mem0) (R : RefProgress L mem0 X I)
    (F : Facts P L X) (hX : Consistent L kernel Assumptions.all mem0 X) :
    CollLead mem0 (timed L I) X (wkey L) (fun g d => cls g d = .coll) where
  rel :=
    { shape := R.collShape
      released := fun hg hw hσ hk hσ' hk' hc hrel =>
        .inl (collReleased_of hpre hsound hs F hX R.tracked R.bar0 R.coll R.collAt hg hw hσ hk
          hσ' hk' hc hrel)
      exit := by
        refine ⟨fun k => (collPcs k.2).length, fun {g d} hg hσ hk => ?_,
          fun {g k pc d} hg hσ he => ?_⟩
        · have hc := R.coll hg hσ
          rw [take_all] at hc
          rw [hc]
          exact collOf_lt_length (coll_pc hk).1
        · have hc := R.coll hg hσ
          rw [hc, R.exitAt hg hσ he, collOf_exit]
          exact le_rfl
      dead := R.deadReleased
      lag := by
        intro g h d hg hh hw hσ hk hle hnot hlive
        obtain ⟨dh, hσh⟩ : ∃ dh, Frame.stateAt (Thread.code L) X h (X.tr h).length =
            some (some dh) := by
          cases hq : Frame.stateAt (Thread.code L) X h (X.tr h).length with
          | none => exact absurd hq hlive
          | some o =>
            cases o with
            | none => exact absurd hq (R.tracked h _ hh)
            | some dh => exact ⟨dh, rfl⟩
        rw [threadTime_eq hσh]
        have hcg := R.coll hg hσ
        have hch := R.coll hh hσh
        rw [take_all] at hcg hch
        rw [← hw.2] at hch
        rw [hcg, hch] at hle
        have hat := R.collAt hg hσ hk
        have hpcle := pc_le_of_collOf hat hle
        have hall := collPcs_sub _ _ hat
        have h312 : d.site.pc ≤ 312 := by
          revert hall
          generalize d.site.pc = p
          revert p
          decide
        rcases Nat.lt_or_eq_of_le hpcle with hlt | heq
        · exact timeAt_lt_start hlt (by omega) (sub_le _)
        · exfalso
          refine hnot ⟨?_, dh, hσh, coll_of_pc (heq ▸ hall)⟩
          rw [hcg, hch, heq] }
  kind := R.collKind

/-! ### Warp matrix events -/

/-- The matrix events of a compute thread at the exit: 182 per tile. -/
theorem matrix_at_exit (R : RefProgress L mem0 X I) {g k pc : Nat} {d : Thread.D}
    (hg : g < L.threads) (hc : g % L.block < 128)
    (hσ : Frame.stateAt (Thread.code L) X g k = some (some d))
    (he : X.get (g, k) = some ⟨pc, .exit⟩) :
    ((X.tr g).take k).countP isMatrix = 182 * I.tiles g := by
  have hpc := R.exitAt hg hσ he
  rw [R.matrix hg hσ hc, R.tile_end hg hσ (by omega)]
  unfold matBefore
  rw [ite_eq_left (by omega), Nat.add_zero]

/-- The matrix events of a compute thread at a matrix event: fewer than 182 per tile. -/
theorem matrix_lt (R : RefProgress L mem0 X I) {g : Nat} {d : Thread.D} (hg : g < L.threads)
    (hσ : Frame.stateAt (Thread.code L) X g (X.tr g).length = some (some d))
    (hk : siteCls d.site = .matrix) :
    g % L.block < 128 ∧ (X.tr g).countP isMatrix = 182 * I.tile g d + matBefore d.site ∧
      matBefore d.site < 182 ∧ I.tile g d < I.tiles g := by
  obtain ⟨hc, ht⟩ := R.tile_matrix hg hσ hk
  have hm := R.matrix hg hσ hc
  rw [take_all] at hm
  exact ⟨hc, hm, matBefore_lt hk, ht⟩

set_option maxRecDepth 100000 in
/-- **`Premises2.matrix`**: the facts of the warp matrix events. -/
theorem prem_matrix (hpre : Pre P L mem0)
    (hsound : ∀ g < L.threads, (Thread.code L g).Sound)
    (hs : SafeGoal kernel Assumptions.all L mem0)
    (hT : ∀ g, I.tiles g = ctaTiles P (g / L.block)) (R : RefProgress L mem0 X I)
    (hmax : Maximal L kernel Assumptions.all mem0 X) :
    MatrixFacts (timed L I) X (wkey L) (fun g d => cls g d = .matrix) where
  shape := by
    refine ⟨fun _ n => matOp (n % 182), fun _ _ => matOp_laneClosed _,
      fun {g d t m} hg hσ hk hat hout => ?_⟩
    rcases R.matrixShape hg hσ hk hat hout with hub | ⟨pc, op, own, k, hget, hpc, hm⟩
    · exact .inl hub
    · have hop : matOp ((X.tr g).countP isMatrix % 182) = (pc, op) := by
        unfold matOp
        rw [List.getD_eq_getElem?_getD, hget]
        rfl
      refine .inr ?_
      dsimp only
      rw [hop]
      exact ⟨hpc, own, k, hm⟩
  last := fun hg hσ hk => R.matrixPrev hg hσ hk
  exit := by
    have hb := hpre.block
    refine ⟨fun k => if k.2 < 4 then 182 * ctaTiles P k.1 else 0, fun {g d} hg hσ hk => ?_,
      fun {g k pc d} hg hσ he => ?_⟩
    · obtain ⟨hc, hm, hlt, ht⟩ := matrix_lt R hg hσ hk
      have hw : (wkey L g).2 < 4 := by
        unfold wkey
        simp only
        omega
      dsimp only
      rw [ite_eq_left hw, hm]
      have h1 : (wkey L g).1 = g / L.block := rfl
      rw [h1, ← hT g]
      have : 182 * (I.tile g d + 1) ≤ 182 * I.tiles g := Nat.mul_le_mul_left _ ht
      omega
    · dsimp only
      by_cases hw : (wkey L g).2 < 4
      · have hc : g % L.block < 128 := by
          unfold wkey at hw
          simp only at hw
          omega
        rw [ite_eq_left hw, matrix_at_exit R hg hc hσ he]
        have h1 : (wkey L g).1 = g / L.block := rfl
        rw [h1, ← hT g]
      · rw [ite_eq_right hw]
        exact Nat.zero_le _
  lag := by
    intro g h d hg hh hw hσ hk hle hnot
    have hX := hmax.1
    have hub := safe_noUb (hs.2 X hX)
    have hb := hpre.block
    obtain ⟨hc, hm, hlt, ht⟩ := matrix_lt R hg hσ hk
    have hch : h % L.block < 128 := by
      have h1 := hw.2
      have h2 : g % L.block < 192 := by rw [hb]; exact Nat.mod_lt _ (by decide)
      have h3 : h % L.block < 192 := by rw [hb]; exact Nat.mod_lt _ (by decide)
      omega
    have hTh : I.tiles h = I.tiles g := by rw [hT, hT, hw.1.2.2]
    -- the lane behind has not exited: at the exit it would have made every matrix event
    have hne : ∀ k pc, X.get (h, k) ≠ some ⟨pc, .exit⟩ := by
      intro k pc hx
      obtain ⟨dx, hdx⟩ := Frame.state_of_noUb hsound hX R.tracked hub hx
      have h1 := matrix_at_exit R hh hch hdx hx
      have h2 := (List.take_sublist k (X.tr h)).countP_le (p := isMatrix)
      have : 182 * (I.tile g d + 1) ≤ 182 * I.tiles g := Nat.mul_le_mul_left _ ht
      rw [hTh] at h1
      omega
    obtain ⟨dh, hσh⟩ := live_of_maximal hsound hs R hmax (pending_of_noExit hX hh hne)
    rw [threadTime_eq hσh]
    have hmh := R.matrix hh hσh hch
    rw [take_all] at hmh
    have hr := matrix_pc_range hk
    have hgle := R.tile_le hg hσ
    have hsub := sub_le dh.site
    unfold time
    rw [hTh]
    by_cases h1 : dh.site.pc ≤ 1402
    · exact timeAt_lt_pc (by omega) hsub (by omega)
    by_cases h2 : 3113 ≤ dh.site.pc
    · exfalso
      have hty := R.tile_end hh hσh h2
      have : 182 * (I.tile g d + 1) ≤ 182 * I.tiles g := Nat.mul_le_mul_left _ ht
      rw [hty, hTh] at hmh
      omega
    have h3 : I.tile h dh ≤ I.tile g d := by
      by_contra hgt
      have : 182 * (I.tile g d + 1) ≤ 182 * I.tile h dh := Nat.mul_le_mul_left _ (by omega)
      omega
    rcases Nat.lt_or_eq_of_le h3 with hlt' | heq'
    · exact timeAt_lt_tile (by omega) hsub hlt' hgle (by omega)
    · rw [heq'] at hmh ⊢
      rcases mat_order hk (by omega) (by omega : matBefore dh.site ≤ matBefore d.site) with
        hpc | ⟨hpc, hcls | hs'⟩
      · exact timeAt_lt_pc hpc hsub fun _ _ => rfl
      · exfalso
        refine hnot ⟨?_, dh, hσh, hcls⟩
        rw [hm, hmh, matBefore_eq_of_pc hk hcls hpc]
      · rw [hpc]
        exact timeAt_lt_sub hr.1 (by omega) hs'

end

end PTX.Kernels.FlashKdaFwd.Proof.Progress

end

end

section

public section

/-!
# The premise `freeTmpl`: a thread at a free site performs a free event

A state of class `free` (`siteCls`, `Defs.lean`) is at a site whose kind is none of: a shuffle,
an election, an `mbarrier.try_wait`, the matrix event of a warp matrix instruction. The
premise `Premises2.freeTmpl` asks that the template of the next event of a thread at such a
state is undefined behaviour or one of the ten "free" templates, which the dispatcher steps
without looking at another thread (`FreeTmpl`, `Proof/Progress/Progress.lean`).

The proof has no case per site. A sound machine's template at a state is the template of the
instruction at the state's site (`PCC.Code.site_out`); the kind of that instruction at the
state's sub-step is the kind of the site (`Ref.site_op`, an evaluated scan of the program,
`Proof/Ref/Kinds/Table.lean`); and `tmpl_free` shows, for every instruction, that a free kind
has a free template:

* an ordinary instruction: by the library's classification of templates
  (`V5.Domain.eventTmpl_opTmpl`). Loads and stores through computed shared addresses are
  ordinary reads and writes (a store instruction's template has no release semantics);
* a `trap` (the decoded `brkpt`): its template is undefined behaviour;
* an `ldmatrix` at sub-step 0: the lane reads its row (`matrix_free`); an `stmatrix` at
  sub-step 1: the lane writes its row; at the other sub-step each is at its matrix event,
  which is not of class `free`;
* the later elements of the vector load are reads of the same load instruction.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Progress

open PTX PTX.V5.Progress PTX.PCC PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Protocol
open PTX.Kernels.FlashKdaFwd.Proof.Thread (Site)
open PTX.Kernels.FlashKdaFwd.Proof.Ref (SiteKind)

noncomputable section

variable {A : List Assumption} {L : Launch} {g : Nat} {t : TState} {κ : SiteKind}

/-- **The free events of a warp matrix instruction**: the row read of an `ldmatrix` (sub-step
0) and the row write of an `stmatrix` (sub-step 1). -/
theorem matrix_free {i : MatrixInstr} (hκ : Ref.opKind t.sub (.matrix i) = some κ)
    (hf : kindCls κ = .free) :
    (∃ f, matrixTmpl L g t i = .ub f) ∨ FreeTmpl (matrixTmpl L g t i) := by
  have hlane : laneOf L g < 32 := Nat.mod_lt _ (by decide)
  unfold matrixTmpl
  split
  · split
    · -- a matrix load or store
      rename_i m hrule hop
      simp only [Ref.opKind, hop] at hκ
      unfold matrixMoveTmpl
      dsimp only
      split
      · -- `stmatrix`
        rename_i hst
        simp only [hst, ↓reduceIte, Option.some.injEq] at hκ
        split
        · rename_i hs
          simp only [hs, ↓reduceIte] at hκ
          subst hκ
          cases hf
        · split
          · exact .inl ⟨_, rfl⟩
          · exact .inr (FreeTmpl.store ⟨_, _, _, rfl, rfl⟩)
      · -- `ldmatrix`
        rename_i hst
        simp only [hst, Bool.false_eq_true, ↓reduceIte] at hκ
        split at hκ
        · rename_i h32
          simp only [Option.some.injEq] at hκ
          split
          · split
            · exact .inl ⟨_, rfl⟩
            · exact .inr (FreeTmpl.read ⟨_, _, rfl⟩)
          · rename_i hs
            have hs0 : t.sub ≠ 0 := fun h0 => hs ⟨by omega, h0⟩
            simp only [hs0, ↓reduceIte] at hκ
            subst hκ
            cases hf
        · cases hκ
    · -- `movmatrix`
      rename_i d a hrule hop hd hs
      simp only [Ref.opKind, hop, Option.some.injEq] at hκ
      subst hκ
      cases hf
    · -- `mma`
      rename_i s hrule hop
      simp only [Ref.opKind, hop, Option.some.injEq] at hκ
      subst hκ
      cases hf
    · exact .inl ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- **An instruction at a sub-step of a free kind has a free template**, or its template is
undefined behaviour. -/
theorem tmpl_free {op : Op} (hκ : Ref.opKind t.sub op = some κ) (hf : kindCls κ = .free) :
    (∃ f, eventTmpl A L g t op = .ub f) ∨ FreeTmpl (eventTmpl A L g t op) := by
  have hkind := V5.Domain.eventTmpl_opTmpl (A := A) (L := L) (g := g) (t := t) op
  cases op
  case matrix i => exact matrix_free hκ hf
  case trap => exact .inl ⟨_, rfl⟩
  case ret => exact hkind.imp_right FreeTmpl.exit
  case exit => exact hkind.imp_right FreeTmpl.exit
  case mbarInit => exact hkind.imp_right FreeTmpl.init
  case fenceMbarInit => exact hkind.imp_right fun h => .quiet (.inr (.inl h))
  case bulkCommit => exact hkind.imp_right fun h => .quiet (.inr (.inr (.inr h)))
  case barSync => exact hkind.imp_right fun ⟨id, u, c, hm⟩ => .bar ⟨id, u, c, .sync, hm⟩
  case barSyncN => exact hkind.imp_right fun ⟨id, u, c, hm⟩ => .bar ⟨id, u, c, .sync, hm⟩
  case mbarArrive => exact hkind.imp_right FreeTmpl.arrive
  case cpTensor => exact hkind.imp_right FreeTmpl.tensorLoad
  case cpTensorStore => exact hkind.imp_right FreeTmpl.tensorStore
  case bulkWait => exact hkind.imp_right FreeTmpl.bulkWait
  case fence f =>
    cases f with
    | thread _ _ => cases hκ
    | proxy _ _ _ => exact hkind.imp_right fun ⟨u, hm⟩ => .quiet (.inl ⟨_, _, u, hm⟩)
  case mem a =>
    simp only [Ref.opKind] at hκ
    split at hκ
    · cases hκ
    · rename_i hk hs hn _
      simp only [V5.Domain.OpTmpl, V5.Domain.OpEv, hk, hs, hn] at hkind
      apply hkind.imp_right
      first
        | exact FreeTmpl.read
        | exact fun ⟨a, k, hm, _⟩ => .read ⟨a, k, hm⟩
    · rename_i hk hs
      simp only [V5.Domain.OpTmpl, V5.Domain.OpEv, hk, hs] at hkind
      exact hkind.imp_right FreeTmpl.store
    · cases hκ
  all_goals
    exfalso
    simp only [Ref.opKind] at hκ
    first
      | (cases hκ <;> cases hf)
      | (split at hκ <;> cases hκ <;> cases hf)

variable {X : Execution}

/-- **`Premises2.freeTmpl`**: the template a state of class `free` reaches is undefined
behaviour or a free template. -/
theorem prem_freeTmpl (hsound : (Thread.code L g).Sound) {d : Thread.D} {m : Tmpl}
    (hc : cls g d = .free) (hat : (Thread.code L g).AtD d t) (hinv : (Thread.code L g).inv d)
    (hout : out kernel Assumptions.all L g t = .ev m) : (∃ f, m = .ub f) ∨ FreeTmpl m := by
  obtain ⟨ins, hcode, hnl, hgd⟩ := (hsound.steps d).site hinv
  have hgh : guardHolds t ins.guard = .ok true := by
    cases hgi : ins.guard with
    | none => rfl
    | some pg =>
      rw [hgi] at hgd
      obtain ⟨r, neg⟩ := pg
      have hr : t.regs r = some (.pred (!neg)) := by
        have hmem : ∀ F, Proof.Holds t.regs F → (r, Value.pred (!neg)) ∈ F →
            t.regs r = some (.pred (!neg)) := fun F => by
          induction F with
          | nil => intro _ hm; cases hm
          | cons y ys ih =>
            intro hh hm
            rcases List.mem_cons.mp hm with rfl | hm
            · exact hh.1
            · exact ih hh.2 hm
        exact hmem _ hat.2.2.2.2 hgd
      cases neg <;> simp [guardHolds, readReg, hr, bind, Except.bind, pure, Except.pure]
  have ho : out kernel Assumptions.all L g t = .ev (eventTmpl Assumptions.all L g t ins.op) := by
    simp [out, hat.1, hat.2.2.2.1, hcode, hgh, hnl]
  rw [hout] at ho
  have hm : m = eventTmpl Assumptions.all L g t ins.op := by injection ho
  subst hm
  have hκ := Ref.site_op d.site hcode
  have hsub : t.sub = d.site.sub := hat.2.1
  rw [← hsub] at hκ
  exact tmpl_free hκ (by rw [← siteCls_kind]; exact hc)

end

end PTX.Kernels.FlashKdaFwd.Proof.Progress

end

public section

/-!
# The premises about a thread at an `mbarrier.try_wait`: `pollState` and `pollBlk`

A thread at a poll state polls one of the eleven mbarriers of its block (`RefProgress.poll`:
the barrier `b`, the parity, an upper bound on the thread's successful polls of `b` by its
tile index).

**`prem_pollState`** (the polled barrier has a state, that is, it was initialized). The
barrier's owner initialized it before the `bar.sync 0` of ordinal `b.gen`. For the ten
pipeline barriers the poller is in a tile loop and has made six `bar.sync 0`, two more than
needed (`Facts.pollState_of_two`). For the state barrier (`b.gen = 2`) the poller has made
three; if its third `bar.sync 0` is not its last event, the barrier has released and the load
leader has arrived at it (`BarFacts.peer_bar0`); if it is the last event, the thread is
released, so that arrival is ready, and a ready `bar.sync` has every participant's arrival
(`NamedBar.Sources.ready_member_arrival`, `Lemmas/Protocol/NamedBarReady.lean`). Either way
the load leader has made three `bar.sync 0` (`Facts.pollState_of_owner`).

**`prem_pollBlk`** (when the poll would fail, the thread has a blocker: an unfinished
tensor load, or a pending thread at an earlier time). One case per kind of barrier, each from
the protocol layer's count-level blocker and the contract's lower bounds on what a thread at
tile `t` has delivered:

* `loadFull s`, polled by a compute thread at tile `t`. Protocol: the load leader has made at
  most `n` arrivals on it or fewer than `70 (n + 1)` loads, `n` being the poller's successful
  polls. Blocker: the load leader, at tile `t'`. From `uses 3 t' s ≤ n ≤ uses 3 t s` and
  `s = t % 3` (`pollStage`), `t' ≤ t`; in the same tile the leader is in its own loop
  (`region`), whose band of the time table is before the compute band.
* `loadEmpty s`, polled by the load leader at tile `t`. Protocol: some compute thread has made
  one arrival less than the poller's successful polls. Blocker: that compute thread;
  `uses 3 t' s < uses 3 t s`, so `t' < t`.
* `storeFull o`, polled by the store leader at tile `t`. Protocol: some compute thread has
  made exactly the poller's number of successful polls. Blocker: that compute thread; `t' ≤ t`
  as for `loadFull`; in the same tile it is in the compute loop, before the store band.
* `storeEmpty o`, polled by a compute thread at tile `t`. Protocol: the store leader has made
  one arrival less. Blocker: the store leader, `t' < t`.
* `state`, polled by every thread. Protocol: the barrier is in phase 0 (`state_phase_le`) and
  the load leader has not arrived on it or has issued fewer than 16 loads. Blocker: the load
  leader, which is then at or before its third `bar.sync 0` (`arrState`), before the poll.

A blocker that has exited is excluded by the same bounds at its exit state (tile index = tile
count), and one whose machine has stopped by `live_of_maximal`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Progress

open PTX PTX.V5.Progress PTX.PCC PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Protocol
open PTX.Kernels.FlashKdaFwd.Proof.Thread (Site)
open MBarrier

noncomputable section

/-! ### The arithmetic of `uses` and of `bar0Of` -/

/-- A stage has at least as many uses in more tiles. -/
theorem uses_mono {n t t' s : Nat} (h : t ≤ t') : uses n t s ≤ uses n t' s :=
  Nat.div_le_div_right (by omega)

/-- Fewer uses of a stage: fewer tiles. -/
theorem tile_lt_of_uses {n t t' s : Nat} (h : uses n t' s < uses n t s) : t' < t := by
  by_contra hle
  have := uses_mono (n := n) (s := s) (Nat.le_of_not_lt hle)
  omega

/-- No more uses of the stage of tile `t` than before tile `t`: at most `t` tiles (three
stages). -/
theorem tile_le_of_uses3 {t t' s : Nat} (hs : s = t % 3) (h : uses 3 t' s ≤ uses 3 t s) :
    t' ≤ t := by
  unfold uses at h
  omega

/-- The same for two stages. -/
theorem tile_le_of_uses2 {t t' s : Nat} (hs : s = t % 2) (h : uses 2 t' s ≤ uses 2 t s) :
    t' ≤ t := by
  unfold uses at h
  omega

/-- A thread at a later instruction has made at least as many `bar.sync 0`. -/
theorem bar0Of_mono {pc pc' : Nat} (h : pc ≤ pc') : bar0Of pc ≤ bar0Of pc' := by
  unfold bar0Of
  refine List.Sublist.length_le (List.monotone_filter_right _ fun x hx => ?_)
  simp only [decide_eq_true_eq] at hx ⊢
  omega

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution} {I : Nums}

/-- The counts of a prefix of a trace are at most the counts of the trace. -/
theorem arrivals_take_le (m : Loc) (es : List Event) (k : Nat) :
    arrivals m (es.take k) ≤ arrivals m es :=
  (List.take_sublist k es).countP_le

theorem issues_take_le (m : Loc) (es : List Event) (k : Nat) :
    (es.take k).countP (issuesTo m) ≤ es.countP (issuesTo m) :=
  (List.take_sublist k es).countP_le

/-! ### `pollState` -/

set_option maxRecDepth 100000 in
/-- **`Premises2.pollState`**: the barrier a released thread at a poll state polls has a
state. -/
theorem prem_pollState (hpre : Pre P L mem0) (R : RefProgress L mem0 X I) (F : Facts P L X)
    (hX : Consistent L kernel Assumptions.all mem0 X) {g : Nat} {d : Thread.D}
    (hg : g < L.threads) (hrel : Step.Released L X g)
    (hσ : Frame.stateAt (Thread.code L) X g (X.tr g).length = some (some d))
    (hc : cls g d = .poll) (l : Loc) (q : Nat) (ok : Bool) (sc : MbarScope)
    (hev : pollEv L g d ⟨d.site.pc, .wait l q ok true sc⟩) :
    ∃ before, stateBefore (X.objects l) (X.objects l).length = some before := by
  have hb := hpre.block
  obtain ⟨b, -, -, hstart, hfire⟩ := R.poll hg hσ hc
  obtain ⟨t, ins, o, hat, hi, hf⟩ := hev
  obtain ⟨hl, -⟩ := hfire hat hi hf l q ok true sc rfl
  have hcnt := R.bar0 hg hσ
  rw [take_all] at hcnt
  by_cases h2 : b.gen + 2 ≤ bar0Of d.site.pc
  · exact F.pollState_of_two hpre hX hg b hl (by rw [hcnt]; exact h2)
  -- only the state barrier, polled after exactly three `bar.sync 0`, is left
  obtain ⟨j', hj'⟩ := site_of_poll hc
  have h384 : 384 ≤ d.site.pc := by rw [hj']; exact mbarWait_pc_ge j'
  have h3 : 3 ≤ bar0Of d.site.pc := (show bar0Of 384 = 3 by decide) ▸ bar0Of_mono h384
  have hbs : b = .state := by
    by_cases h1402 : d.site.pc ≤ 1402
    · exact hstart h1402
    · have h6 : 6 ≤ bar0Of d.site.pc :=
        (show bar0Of 1403 = 6 by decide) ▸ bar0Of_mono (by omega : 1403 ≤ d.site.pc)
      cases b <;> simp only [Bar.gen] at h2 <;> omega
  subst hbs
  have hc' := cta_lt hb hg
  refine F.pollState_of_owner hpre hX hc' .state hl ?_
  -- the poller's third `bar.sync 0`
  obtain ⟨j, pc, hjlt, hbar, hord⟩ := F.bars.nth_bar0 hX (g := g) (k := (X.tr g).length)
    (q := 2) (by rw [take_all, hcnt]; exact h3)
  have hown : Bar.state.owner L (g / L.block) < L.threads := Bar.owner_lt hb hc' .state
  have hodiv : Bar.state.owner L (g / L.block) / L.block = g / L.block := Bar.owner_div hb .state
  -- the owner's `bar.sync 0` of the same ordinal
  have hpeer : ∃ e pce, X.get (Bar.state.owner L (g / L.block), e) =
      some ⟨pce, .bar 0 none .sync⟩ ∧ bar0Before X (Bar.state.owner L (g / L.block), e) = 2 := by
    by_cases hlast : j + 1 < (X.tr g).length
    · have hsucc := V5.Core.countP_take_succ (p := Execution.isBarId 0) hbar
        (by simp [Execution.isBarId])
      obtain ⟨e, pce, md, he, heq⟩ := F.bars.peer_bar0 hX hb hown hodiv hlast
        (show 2 + 1 ≤ bar0Before X (g, j + 1) by
          unfold bar0Before at hord ⊢
          simp only at hord ⊢
          omega)
      obtain ⟨hmd, -⟩ := F.bars.shape hown he
      subst hmd
      exact ⟨e, pce, he, heq⟩
    · -- the barrier is the poller's last event: it is ready, the thread being released
      have hj : j = (X.tr g).length - 1 := by omega
      have hready : Ready L X (g, j) := by
        rw [hj]
        exact hrel.ready pc _ (hj ▸ hbar) rfl
      by_cases hex : ∃ k pcx, X.get (Bar.state.owner L (g / L.block), k) = some ⟨pcx, .exit⟩
      · obtain ⟨k, pcx, hx⟩ := hex
        have h9 := F.bars.bar0_exit hown hx
        obtain ⟨i, pci, -, hi', hio⟩ := F.bars.nth_bar0 hX
          (g := Bar.state.owner L (g / L.block))
          (k := (X.tr (Bar.state.owner L (g / L.block))).length) (q := 2)
          (by rw [take_all, h9]; decide)
        exact ⟨i, pci, hi', hio⟩
      · have hno : ∀ k pcx, X.get (Bar.state.owner L (g / L.block), k) ≠
            some ⟨pcx, .exit⟩ := fun k pcx h => hex ⟨k, pcx, h⟩
        obtain ⟨i, pci, hi', hio⟩ := (F.bars.sources0 hb).ready_member_arrival hX (shape0 hb)
          hbar hready (g := Bar.state.owner L (g / L.block)) hodiv
          (Bar.owner_warp hb .state) hno
        exact ⟨i, pci, hi', hio.trans hord⟩
  obtain ⟨e, pce, he, heq⟩ := hpeer
  have h1 := V5.Core.countP_take_succ (p := Execution.isBarId 0) he (by simp [Execution.isBarId])
  have h2' := (List.take_sublist (e + 1) (X.tr (Bar.state.owner L (g / L.block)))).countP_le
    (p := Execution.isBarId 0)
  unfold bar0Before at heq
  simp only at heq
  simp only [Bar.gen]
  omega

/-! ### `pollBlk` -/

/-- **The state barrier completes at most one phase**: its count is 1, every arrival on it is
the load leader's, and the load leader arrives once. -/
theorem state_phase_le (hpre : Pre P L mem0) (F : Facts P L X)
    (hX : Consistent L kernel Assumptions.all mem0 X) {c : Nat} (hc : c < L.grid) {st : State}
    (hst : stateBefore (X.objects (Bar.state.loc L c)) (X.objects (Bar.state.loc L c)).length =
      some st) : st.phase ≤ 1 := by
  have hb := hpre.block
  have o := F.state.stateObj F.init F.bars (noEvents hX) hX hb c
  have hff := F.state.faultFree F.init F.bars (noEvents hX) hX hb hc
  have hch := X.objects_checked hX (Bar.state.loc L c)
  have hexp := PairTmaRing.expected_of_init hX o.init o.noInval hst
  have hacc := (hch.accounted o.noInval le_rfl).2 st hst
  simp only [unitsBefore, List.take_length] at hacc
  rw [hexp, o.noInc] at hacc
  -- the units of the history are arrivals of the load leader
  have hunits : arrivalUnits (X.objects (Bar.state.loc L c)) ≤
      (X.objects (Bar.state.loc L c)).countP (MbarRing.Unit.unitsOf (loadLeader L c)) := by
    refine arrivalUnits_le_countP _ fun r hr hf cn tx ha => ?_
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hr
    obtain ⟨h1, -, j, pcj, rel, sc, hid, -⟩ := o.arrive hk ha
    refine ⟨h1, ?_⟩
    simp only [MbarRing.Unit.unitsOf, Bool.and_eq_true]
    exact ⟨countedArrive_iff.mpr ⟨hf, cn, tx, ha⟩, objectThreadSelected_iff.mpr ⟨j, hid⟩⟩
  rw [MbarRing.Unit.unitsOf_eq_arrivals hX hff] at hunits
  -- the load leader arrives once
  have hone : arrivals (Bar.state.loc L c) (X.tr (loadLeader L c)) ≤ 1 := by
    have hy : loadLeader L c < L.threads := thr_lt hb hc (by decide)
    by_contra hgt
    obtain ⟨i, ev, hi, hp, hcnt⟩ := MbarRing.Slot.exists_nth_countP
      (arrivesOn (Bar.state.loc L c)) (xs := X.tr (loadLeader L c)) (c := 1) (by
        unfold arrivals at hgt
        omega)
    obtain ⟨pce, kd⟩ := ev
    have hget : X.get (loadLeader L c, i) = some ⟨pce, kd⟩ := hi
    cases kd with
    | arrive m tx cn rel sc =>
      have hm : m = Bar.state.loc L c := by
        simpa [arrivesOn, sourceArrive] using hp
      subst hm
      have := (F.state.arrive hy hget).2.2.2.2
      unfold arrivals at this
      omega
    | _ => simp [arrivesOn, sourceArrive] at hp
  omega

/-- The state before the exit event of a thread: at the last instruction, at the tile count. -/
theorem exit_state (hsound : ∀ g < L.threads, (Thread.code L g).Sound)
    (hs : SafeGoal kernel Assumptions.all L mem0) (R : RefProgress L mem0 X I)
    (hX : Consistent L kernel Assumptions.all mem0 X) {h k pc : Nat} (hh : h < L.threads)
    (hx : X.get (h, k) = some ⟨pc, .exit⟩) :
    ∃ dk, Frame.stateAt (Thread.code L) X h k = some (some dk) ∧ dk.site.pc = 3835 ∧
      I.tile h dk = I.tiles h := by
  obtain ⟨dk, hdk⟩ := Frame.state_of_noUb hsound hX R.tracked (safe_noUb (hs.2 X hX)) hx
  have hpc := R.exitAt hh hdk hx
  exact ⟨dk, hdk, hpc, R.tile_end hh hdk (by omega)⟩

/-- **A thread of the block that has not exited and whose state is earlier in the time table
is a blocker.** -/
theorem blk_of_earlier (hsound : ∀ g < L.threads, (Thread.code L g).Sound)
    (hs : SafeGoal kernel Assumptions.all L mem0)
    (hT : ∀ g, I.tiles g = ctaTiles P (g / L.block)) (R : RefProgress L mem0 X I)
    (hmax : Maximal L kernel Assumptions.all mem0 X) {g h : Nat} {d : Thread.D}
    (hσ : Frame.stateAt (Thread.code L) X g (X.tr g).length = some (some d))
    (hh : h < L.threads) (hcta : h / L.block = g / L.block)
    (hne : ∀ k pc, X.get (h, k) ≠ some ⟨pc, .exit⟩)
    (hlt : ∀ dh, Frame.stateAt (Thread.code L) X h (X.tr h).length = some (some dh) →
      timeAt (I.tiles g) (I.tile h dh) dh.site.pc dh.site.sub <
        timeAt (I.tiles g) (I.tile g d) d.site.pc d.site.sub) :
    PollBlocker (timed L I) X g := by
  have hp := pending_of_noExit hmax.1 hh hne
  obtain ⟨dh, hσh⟩ := live_of_maximal hsound hs R hmax hp
  refine .inr ⟨h, hp, ?_⟩
  rw [threadTime_eq hσh, threadTime_eq hσ]
  unfold time
  rw [show I.tiles h = I.tiles g by rw [hT, hT, hcta]]
  exact hlt dh hσh

/-- The time comparison of the "full" barriers: a blocker at the poller's tile or an earlier
one, and in the same tile at an earlier instruction, is earlier. -/
theorem time_lt_of_tile_le {T t th pc pch sub subh : Nat} (hsubh : subh ≤ 3) (htle : th ≤ t)
    (ht : t ≤ T) (hpc : 1402 < pc) (hpch : pch ≤ 3112) (hsame : th = t → pch < pc) :
    timeAt T th pch subh < timeAt T t pc sub := by
  rcases Nat.lt_or_eq_of_le htle with h | h
  · exact timeAt_lt_tile hpch hsubh h ht hpc
  · exact timeAt_lt_pc (hsame h) hsubh fun _ _ => h

set_option maxRecDepth 100000 in
/-- **`Premises2.pollBlk`**: when the polled barrier's phase has the poll's parity (the poll
would fail), the thread has a blocker: an unfinished tensor load, or a pending thread at an
earlier time. -/
theorem prem_pollBlk (hpre : Pre P L mem0)
    (hsound : ∀ g < L.threads, (Thread.code L g).Sound)
    (hs : SafeGoal kernel Assumptions.all L mem0)
    (hT : ∀ g, I.tiles g = ctaTiles P (g / L.block)) (R : RefProgress L mem0 X I)
    (F : Facts P L X) (hmax : Maximal L kernel Assumptions.all mem0 X) {g : Nat} {d : Thread.D}
    (hg : g < L.threads)
    (hσ : Frame.stateAt (Thread.code L) X g (X.tr g).length = some (some d))
    (hc : cls g d = .poll) (l : Loc) (q : Nat) (sc : MbarScope) (before : State)
    (hev : pollEv L g d ⟨d.site.pc, .wait l q false true sc⟩)
    (hst : stateBefore (X.objects l) (X.objects l).length = some before)
    (hpar : before.phase % 2 = q % 2) : PollBlocker (timed L I) X g := by
  have hX := hmax.1
  have hb := hpre.block
  have hcg := cta_lt hb hg
  by_cases hno : Descent.Obl L X .tensor
  · exact .inl ⟨.tensor, .inr (.inr (.inl rfl)), hno⟩
  obtain ⟨b, hpoller, hround, hstart, hfire⟩ := R.poll hg hσ hc
  obtain ⟨t, ins, o, hat, hi, hf⟩ := hev
  obtain ⟨hl, hq⟩ := hfire hat hi hf l q false true sc rfl
  have hstage := R.pollStage hg hσ hc hat hi hf q false true sc
  subst hl
  rw [take_all] at hround hq
  rw [hq] at hpar
  have hgle := R.tile_le hg hσ
  obtain ⟨hreg1, hreg2, hreg3⟩ := R.region hg hσ
  have hTg : ∀ h, h / L.block = g / L.block → I.tiles h = I.tiles g := fun h hd => by
    rw [hT, hT, hd]
  -- the three threads with a job, and the facts of a blocker's state
  have hll : loadLeader L (g / L.block) < L.threads := thr_lt hb hcg (by decide)
  have hld : loadLeader L (g / L.block) / L.block = g / L.block := thr_div hb (by decide)
  have hlm : loadLeader L (g / L.block) % L.block = 128 := thr_mod hb (by decide)
  have hsl : storeLeader L (g / L.block) < L.threads := thr_lt hb hcg (by decide)
  have hsd : storeLeader L (g / L.block) / L.block = g / L.block := thr_div hb (by decide)
  have hsm : storeLeader L (g / L.block) % L.block = 160 := thr_mod hb (by decide)
  cases b with
  | loadFull s =>
    obtain ⟨-, hgc⟩ := hpoller
    simp only [Bar.delta, Nat.add_zero] at hpar
    simp only [roundOf] at hround
    obtain ⟨hstg, htlt⟩ := hstage.1 s rfl
    have hga : computeThread L (g / L.block) ⟨g % L.block, hgc⟩ = g := thr_eq hb g
    obtain ⟨hph, hshort⟩ := F.load.full_blocked F.init F.bars (noEvents hX) hX hb hcg s hno
      ⟨g % L.block, hgc⟩ hst (by rw [hga]; exact hpar)
    rw [hga] at hph
    have hbound : ∀ k dk,
        Frame.stateAt (Thread.code L) X (loadLeader L (g / L.block)) k = some (some dk) →
          I.tile (loadLeader L (g / L.block)) dk ≤ I.tile g d := by
      intro k dk hdk
      obtain ⟨ha1, ha2⟩ := R.arrLoadFull hll hdk (by rw [hld]) s
      rw [hld] at ha1 ha2
      have h1 := arrivals_take_le ((Bar.loadFull s).loc L (g / L.block))
        (X.tr (loadLeader L (g / L.block))) k
      have h2 := issues_take_le ((Bar.loadFull s).loc L (g / L.block))
        (X.tr (loadLeader L (g / L.block))) k
      refine tile_le_of_uses3 hstg ?_
      simp only [arrivals, PCC.okPolls, V5.okPolls] at *
      rcases hshort with h | h <;> omega
    have hpc : 2105 < d.site.pc := by
      by_contra hle
      by_cases h14 : d.site.pc ≤ 1402
      · cases hstart h14
      · have := hreg1 (by omega) (by omega)
        omega
    refine blk_of_earlier hsound hs hT R hmax hσ hll hld ?_ ?_
    · intro k pc hx
      obtain ⟨dk, hdk, -, htk⟩ := exit_state hsound hs R hX hll hx
      have := hbound k dk hdk
      rw [htk, hTg _ hld] at this
      omega
    · intro dh hσh
      have hle := hbound _ dh hσh
      obtain ⟨-, hr2, hr3⟩ := R.region hll hσh
      have hend : ¬ 3113 ≤ dh.site.pc := fun h3 => by
        have := R.tile_end hll hσh h3
        rw [hTg _ hld] at this
        omega
      refine time_lt_of_tile_le (sub_le _) hle hgle (by omega) (by omega) fun _ => ?_
      by_contra hge
      by_cases h29 : dh.site.pc ≤ 2944
      · have := hr2 (by omega) h29
        omega
      · have := hr3 (by omega) (by omega)
        omega
  | loadEmpty s =>
    simp only [Bar.delta] at hpar
    simp only [roundOf] at hround
    have hgl : g = loadLeader L (g / L.block) := hpoller
    obtain ⟨hph, a, hunits⟩ := F.load.empty_blocked F.init F.bars (noEvents hX) hX hb hcg s
      hst (by rw [← hgl]; exact hpar)
    rw [← hgl] at hph
    rw [MbarRing.Unit.unitsOf_eq_arrivals hX
      (F.load.empty_faultFree F.init F.bars (noEvents hX) hX hb hcg s)] at hunits
    have hh := computeThread_lt (L := L) hb hcg a
    have hhd := computeThread_div (L := L) (c := g / L.block) hb a
    have hhm : computeThread L (g / L.block) a % L.block < 128 := by
      unfold computeThread
      rw [thr_mod hb (by have := a.isLt; omega)]
      exact a.isLt
    have hbound : ∀ k dk,
        Frame.stateAt (Thread.code L) X (computeThread L (g / L.block) a) k = some (some dk) →
          I.tile (computeThread L (g / L.block) a) dk < I.tile g d := by
      intro k dk hdk
      have ha := R.arrLoadEmpty hh hdk hhm s
      rw [hhd] at ha
      have h1 := arrivals_take_le ((Bar.loadEmpty s).loc L (g / L.block))
        (X.tr (computeThread L (g / L.block) a)) k
      exact tile_lt_of_uses (n := 3) (s := s.val)
        (by simp only [arrivals, PCC.okPolls, V5.okPolls] at *; omega)
    have hpc : 1402 < d.site.pc := by
      by_contra hle
      cases hstart (by omega)
    refine blk_of_earlier hsound hs hT R hmax hσ hh hhd ?_ ?_
    · intro k pc hx
      obtain ⟨dk, hdk, -, htk⟩ := exit_state hsound hs R hX hh hx
      have := hbound k dk hdk
      rw [htk, hTg _ hhd] at this
      omega
    · intro dh hσh
      have hlt := hbound _ dh hσh
      have hend : ¬ 3113 ≤ dh.site.pc := fun h3 => by
        have := R.tile_end hh hσh h3
        rw [hTg _ hhd] at this
        omega
      exact timeAt_lt_tile (by omega) (sub_le _) hlt hgle hpc
  | storeFull s =>
    simp only [Bar.delta, Nat.add_zero] at hpar
    simp only [roundOf] at hround
    have hgl : g = storeLeader L (g / L.block) := hpoller
    obtain ⟨hstg, htlt⟩ := hstage.2 s rfl
    obtain ⟨hph, a, hunits⟩ := F.store.full_blocked F.init F.bars (noEvents hX) hX hb hcg s
      hst (by rw [← hgl]; exact hpar)
    rw [← hgl] at hph
    rw [MbarRing.Unit.unitsOf_eq_arrivals hX
      (F.store.full_faultFree F.init F.bars (noEvents hX) hX hb hcg s)] at hunits
    have hh := computeThread_lt (L := L) hb hcg a
    have hhd := computeThread_div (L := L) (c := g / L.block) hb a
    have hhm : computeThread L (g / L.block) a % L.block < 128 := by
      unfold computeThread
      rw [thr_mod hb (by have := a.isLt; omega)]
      exact a.isLt
    have hbound : ∀ k dk,
        Frame.stateAt (Thread.code L) X (computeThread L (g / L.block) a) k = some (some dk) →
          I.tile (computeThread L (g / L.block) a) dk ≤ I.tile g d := by
      intro k dk hdk
      have ha := R.arrStoreFull hh hdk hhm s
      rw [hhd] at ha
      have h1 := arrivals_take_le ((Bar.storeFull s).loc L (g / L.block))
        (X.tr (computeThread L (g / L.block) a)) k
      exact tile_le_of_uses2 hstg
        (by simp only [arrivals, PCC.okPolls, V5.okPolls] at *; omega)
    have hgm : g % L.block = 160 := by rw [hgl]; exact hsm
    have hpc : 2944 < d.site.pc := by
      by_contra hle
      by_cases h14 : d.site.pc ≤ 1402
      · cases hstart h14
      · by_cases h21 : d.site.pc ≤ 2105
        · have := hreg1 (by omega) h21
          omega
        · have := hreg2 (by omega) (by omega)
          omega
    refine blk_of_earlier hsound hs hT R hmax hσ hh hhd ?_ ?_
    · intro k pc hx
      obtain ⟨dk, hdk, -, htk⟩ := exit_state hsound hs R hX hh hx
      have := hbound k dk hdk
      rw [htk, hTg _ hhd] at this
      omega
    · intro dh hσh
      have hle := hbound _ dh hσh
      obtain ⟨hr1, -, hr3⟩ := R.region hh hσh
      have hend : ¬ 3113 ≤ dh.site.pc := fun h3 => by
        have := R.tile_end hh hσh h3
        rw [hTg _ hhd] at this
        omega
      refine time_lt_of_tile_le (sub_le _) hle hgle (by omega) (by omega) fun _ => ?_
      by_contra hge
      have := hr3 (by omega) (by omega)
      omega
  | storeEmpty s =>
    obtain ⟨-, hgc⟩ := hpoller
    simp only [Bar.delta] at hpar
    simp only [roundOf] at hround
    have hga : computeThread L (g / L.block) ⟨g % L.block, hgc⟩ = g := thr_eq hb g
    obtain ⟨hph, hunits⟩ := F.store.empty_blocked F.init F.bars (noEvents hX) hX hb hcg s
      ⟨g % L.block, hgc⟩ hst (by rw [hga]; exact hpar)
    rw [hga] at hph
    rw [MbarRing.Unit.unitsOf_eq_arrivals hX
      (F.store.empty_faultFree F.init F.bars (noEvents hX) hX hb hcg s)] at hunits
    have hbound : ∀ k dk,
        Frame.stateAt (Thread.code L) X (storeLeader L (g / L.block)) k = some (some dk) →
          I.tile (storeLeader L (g / L.block)) dk < I.tile g d := by
      intro k dk hdk
      have ha := R.arrStoreEmpty hsl hdk (by rw [hsd]) s
      rw [hsd] at ha
      have h1 := arrivals_take_le ((Bar.storeEmpty s).loc L (g / L.block))
        (X.tr (storeLeader L (g / L.block))) k
      exact tile_lt_of_uses (n := 2) (s := s.val)
        (by simp only [arrivals, PCC.okPolls, V5.okPolls] at *; omega)
    have hpc : 1402 < d.site.pc := by
      by_contra hle
      cases hstart (by omega)
    refine blk_of_earlier hsound hs hT R hmax hσ hsl hsd ?_ ?_
    · intro k pc hx
      obtain ⟨dk, hdk, -, htk⟩ := exit_state hsound hs R hX hsl hx
      have := hbound k dk hdk
      rw [htk, hTg _ hsd] at this
      omega
    · intro dh hσh
      have hlt := hbound _ dh hσh
      have hend : ¬ 3113 ≤ dh.site.pc := fun h3 => by
        have := R.tile_end hsl hσh h3
        rw [hTg _ hsd] at this
        omega
      exact timeAt_lt_tile (by omega) (sub_le _) hlt hgle hpc
  | state =>
    simp only [Bar.delta, Nat.add_zero] at hpar
    simp only [roundOf] at hround
    have hph : before.phase = 0 := by
      have := state_phase_le hpre F hX hcg hst
      omega
    have hshort := F.state.short F.init F.bars (noEvents hX) hX hb hcg hno hst
    rw [hph] at hshort
    have hbound : ∀ k dk,
        Frame.stateAt (Thread.code L) X (loadLeader L (g / L.block)) k = some (some dk) →
          dk.site.pc ≤ 379 := by
      intro k dk hdk
      by_contra hgt
      obtain ⟨ha1, ha2⟩ := R.arrState hll hdk (by rw [hld]) (by omega)
      rw [hld] at ha1 ha2
      have h1 := arrivals_take_le (Bar.state.loc L (g / L.block))
        (X.tr (loadLeader L (g / L.block))) k
      have h2 := issues_take_le (Bar.state.loc L (g / L.block))
        (X.tr (loadLeader L (g / L.block))) k
      rcases hshort with h | h <;> omega
    obtain ⟨j', hj'⟩ := site_of_poll hc
    have h384 : 384 ≤ d.site.pc := by rw [hj']; exact mbarWait_pc_ge j'
    refine blk_of_earlier hsound hs hT R hmax hσ hll hld ?_ ?_
    · intro k pc hx
      obtain ⟨dk, hdk, hpk, -⟩ := exit_state hsound hs R hX hll hx
      have := hbound k dk hdk
      omega
    · intro dh hσh
      have := hbound _ dh hσh
      exact timeAt_lt_pc (by omega) (sub_le _) (by omega)

end

end PTX.Kernels.FlashKdaFwd.Proof.Progress

/-!
# Progress of the FlashKDA kernel from the layers' contracts

`progress_of_ref` assembles the premises of the dispatcher (`Premises2`, `Dispatch.lean`) for
the thread machine, the time table `timed L I`, the classes `cls`, the warp key `wkey L`, the
event shape `pollEv L` and the barrier groups `barG`, and concludes `ProgressGoal`: given
safety, every maximal execution is complete. Every premise is derived; the hypotheses of the
theorem are what the other layers deliver:

* `hpre`: the precondition of the specification. It makes the thread machines sound
  (`Thread.sound`) and fixes the block size.
* `hT`: the tile count the reference layer chose for a thread is the tile count of the thread's
  block in the specification (`Protocol.ctaTiles`). It is a statement about the numbers `I`
  only, true by definition if `I.tiles g` is defined as `ctaTiles P (g / L.block)`.
* `hR`: the reference layer's contract for progress (`RefProgress`, `Contract.lean`), for
  every consistent execution.
* `hF`, `hU`: the protocol layer's contracts (`Protocol.Facts`; the classification of the
  buffer region `UnionFacts` with the coverage `StoreCover`), which the reference layer proves.
* `hreads`: the conflicts at read bytes are ordered (from the safety facts, `Proof/Top`).
* `htensor`: every tensor load is routed to its block, has a valid descriptor and reads launch
  bytes that nothing writes (reference layer).
* `hs`: the safety goal.

Where each premise comes from: `sound` — `Thread.sound`; `tracked`, `barAfter` — the contract
(`Instance.lean`); `started`, `pollOp`, `pollShape`, `pollTime`, `block32`, `keyWarp` — static
(`Instance.lean`); `freeTmpl` — `Free.lean`; `barLag`, `coll`, `matrix` — `Lag.lean`;
`pollState`, `pollBlk` — `Poll.lean`; `barGroup`, `storeSources` — the protocol layer
(`Proof/Protocol/Export.lean`); `readWf`, `guard`, `noRelease`, `noReleaseRmw`, `noFence` —
`Proof/Progress/Kda.lean` and `Guard.lean`.
-/

namespace PTX.Kernels.FlashKdaFwd.Proof.Progress

open PTX PTX.V5.Progress PTX.Step PTX.Kernels.FlashKdaFwd PTX.Kernels.FlashKdaFwd.Protocol

noncomputable section

variable {L : Launch} {P : Params} {mem0 : Mem0} {I : Nums}

set_option maxRecDepth 100000 in
/-- **Progress of the FlashKDA kernel**: given safety, every maximal execution is complete. -/
theorem progress_of_ref (hpre : Pre P L mem0)
    (hT : ∀ g, I.tiles g = ctaTiles P (g / L.block))
    (hR : ∀ X, Consistent L kernel Assumptions.all mem0 X → RefProgress L mem0 X I)
    (hF : ∀ X, Consistent L kernel Assumptions.all mem0 X → Facts P L X)
    (hU : ∀ X, Consistent L kernel Assumptions.all mem0 X →
      ∃ O, UnionFacts L X (ctaTiles P) O ∧ StoreCover L X O)
    (hreads : ∀ X, Consistent L kernel Assumptions.all mem0 X → ReadsOrdered L X)
    (htensor : ∀ X, Maximal L kernel Assumptions.all mem0 X → TensorSources L mem0 X)
    (hs : SafeGoal kernel Assumptions.all L mem0) :
    ProgressGoal kernel Assumptions.all L mem0 :=
  have hsound : ∀ g < L.threads, (Thread.code L g).Sound := fun _ hg => Thread.sound hpre hg
  progress_of (M := timed L I) (cls := cls) (key := wkey L) (pollEv := pollEv L) (G := barG)
    asmOk codeOk
    { sound := fun g hg => Ref.siteMachine_sound (hsound g hg)
      tracked := fun X hX => (hR X hX).tracked
      block32 := prem_block32 hpre.block
      keyWarp := wkey_eq
      started := fun _ _ _ _ _ hσ hc => prem_started hσ hc
      freeTmpl := fun _ _ _ _ _ _ hg _ hc hat hinv hout =>
        prem_freeTmpl (hsound _ hg) hc hat hinv hout
      readWf := fun _ hmax => readWf_of_safe hs hmax.1
      reads := hreads
      guard := fun X hX => syncGuarded hX (hs.2 X hX)
      noRelease := fun _ hX _ _ _ _ he => noReleasingStore hX he
      noReleaseRmw := fun _ hX _ _ _ _ _ he => (noAtomicEvent hX he).elim
      noFence := fun _ hX _ _ _ => noThreadFence hX
      pollOp := fun hc ins hi => prem_pollOp (L := L) hc ins hi
      pollShape := fun _ _ hat _ hi hf => prem_pollShape hat hi hf
      pollState := fun X hmax _ _ hp hrel hσ hc l q ok sc hev =>
        prem_pollState hpre (hR X hmax.1) (hF X hmax.1) hmax.1 hp.1 hrel hσ hc l q ok sc hev
      pollBlk := fun X hmax _ _ hp _ hσ hc l q sc before hev hst _ hpar =>
        prem_pollBlk hpre hsound hs hT (hR X hmax.1) (hF X hmax.1) hmax hp.1 hσ hc l q sc
          before hev hst hpar
      pollTime := fun hc => prem_pollTime hc
      coll := fun X hmax => prem_coll hpre hsound hs (hR X hmax.1) (hF X hmax.1) hmax.1
      matrix := fun X hmax => prem_matrix hpre hsound hs hT (hR X hmax.1) hmax
      barGroup := fun X hmax _ _ _ _ _ _ hg he =>
        prem_barGroup (hF X hmax.1).bars hpre.block hg he
      barAfter := fun X hmax _ _ _ _ _ _ _ hg he hσ => prem_barAfter (hR X hmax.1) hg he hσ
      barLag := fun X hmax _ _ _ _ _ _ _ hg hy hcta hG he hσ hle =>
        prem_barLag hpre hsound hs hT (hR X hmax.1) (hF X hmax.1) hmax hg hy hcta hG he hσ hle
      tensorSources := htensor
      storeSources := fun X hmax => by
        obtain ⟨O, U, C⟩ := hU X hmax.1
        exact (hF X hmax.1).storeSources hpre hmax.1 U C }
    hs

end

end PTX.Kernels.FlashKdaFwd.Proof.Progress

end

end

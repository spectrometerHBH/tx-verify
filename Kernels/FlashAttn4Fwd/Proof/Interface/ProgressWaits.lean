-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Ref.Sites

public import Kernels.FlashAttn4Fwd.Proof.Interface
public import Kernels.FlashAttn4Fwd.Proof.Interface.Cluster
public import Kernels.FlashAttn4Fwd.Proof.Interface.Stats
public import Kernels.FlashAttn4Fwd.Proof.Interface.Tmem
public import Kernels.FlashAttn4Fwd.Proof.Ref.Roles
public import Lemmas.Kernel.Progress.Rank

public section

/-! # What the thread layer exports for the progress at the collective waits

A pending thread whose last event is a collective operation that has not returned waits for the
lanes that have not reached it (or, for a paired Tensor Memory operation, for the allocators).
The progress layer ranks a thread by the time of its machine state (`stateTime`); the facts
here place the lanes a blocked thread waits for no later than the operation, and the blocked
thread's state after the operation later than it. One structure per collective:

* `RegWaitFacts`: the register requests (`setmaxnreg`, at `regT`);
* `TcWaitFacts`: the warp-collective `tcgen05` events (a lane's `k`-th is at one site, item and
  trip across its warp);
* `TmemWaitFacts`: the paired Tensor Memory operations of warp 12 of the two CTAs of a cluster;
* `ClusterWaitFacts`: the prologue's cluster-barrier arrival and wait;
* `BarWaitFacts`: the named barriers (barrier 2's two generations and the statistics barriers).

Each is a fact of single threads' events and machine states, from the roles' run invariants and
the site tables of `Thread/Roles.lean`. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof
open PTX

noncomputable section

/-- The time of a machine state of thread `g`. -/
@[expose] def stateTime (L : Launch) (g : Nat) : ThreadD → Nat
  | .inl p => Progress.Time.prologue p.site
  | .inr (.idle s) => Progress.Time.idle s.site
  | .inr (.loader d) => Progress.Time.loader (Work.n L) (Work.T L g) d
  | .inr (.mma d) => Progress.Time.mma (Work.n L) (Work.T L g) d
  | .inr (.store d) => Progress.Time.store (Work.n L) (Work.T L g) d
  | .inr (.softmax d) => Progress.Time.softmax (Work.n L) (Work.T L g) (Softmax.stOf L g) d
  | .inr (.corr d) => Progress.Time.correction (Work.n L) (Work.T L g) d

/-- The machine of every thread with the site tables' times. -/
abbrev timed (L : Launch) : Sched.Timed kernel asms L := ⟨code L, stateTime L⟩

/-- The current time of thread `g` (`Sched.threadTime` of the site tables): the time of its state
at its trace's end, or, when its machine has stopped there, one more than the time of its state
before its last event (`0` otherwise). -/
scoped notation:max "endTime " L:max X:max => Sched.threadTime (timed L) X

/-- The current time of a thread at a state at its trace's end is that state's time. -/
theorem endTime_of {L : Launch} {X : Execution} {g : Nat} {d : ThreadD}
    (hσ : St L X g (X.tr g).length = some (some d)) : endTime L X g = stateTime L g d :=
  Sched.threadTime_of hσ

/-- The thread layer's facts for the progress of the register requests. -/
structure RegWaitFacts (L : Launch) (X : Execution) : Prop where
  /-- A thread that has made no register request is no later than the requests' time
  (`endTime`): at a prologue state or its role's `setmaxnreg` site, or stopped after a prologue
  event. -/
  before : ∀ {g : Nat}, g < L.threads →
    (∀ j pc inc n inst, X.get (g, j) ≠ some ⟨pc, .setMaxReg inc n inst⟩) →
    endTime L X g ≤ Progress.Time.regT
  /-- After a register request the thread is at a state later than the requests' time. -/
  after : ∀ {g k pc n inst : Nat} {inc : Bool}, g < L.threads →
    X.get (g, k) = some ⟨pc, .setMaxReg inc n inst⟩ →
    ∃ d, St L X g (k + 1) = some (some d) ∧ Progress.Time.regT < stateTime L g d

/-- The thread layer's facts for the progress of the warp-collective `tcgen05` events. -/
structure TcWaitFacts (L : Launch) (X : Execution) : Prop where
  /-- A lane of the warp of `g` that has made at most `k` warp-collective `tcgen05` events is no
  later (`endTime`) than `g`'s state before its `k`-th. -/
  lag : ∀ {g h j k : Nat} {d : ThreadD}, g < L.threads → h < L.threads → SameWarp L g h →
    X.TcK (g, j) k → St L X g j = some (some d) → (X.tr h).countP isTcColl ≤ k →
    endTime L X h ≤ stateTime L g d
  /-- After a warp-collective `tcgen05` event the thread is at a state later than the one
  before it, or its machine has stopped. -/
  after : ∀ {g j k : Nat} {d : ThreadD}, g < L.threads → X.TcK (g, j) k →
    St L X g j = some (some d) →
      (∃ d', St L X g (j + 1) = some (some d') ∧ stateTime L g d < stateTime L g d') ∨
        St L X g (j + 1) = none

/-- The thread layer's facts for the progress of the paired Tensor Memory operations. -/
structure TmemWaitFacts (L : Launch) (X : Execution) : Prop where
  /-- A lane of warp 12 of a CTA of the pair of thread `g`'s CTA that has made at most `n`
  operations is no later (`endTime`) than the state of `g` before its `n`-th operation. -/
  lag : ∀ {g h j n : Nat} {d : ThreadD}, g < L.threads → h < L.threads →
    warpOf L h = 12 → ctaOf L h / 2 = ctaOf L g / 2 →
    (∃ pc grp dst act, X.get (g, j) = some ⟨pc, .tc (.resource grp dst act)⟩) →
    Tmem.Pair.tmemOps ((X.tr g).take j) = n → St L X g j = some (some d) →
    Tmem.Pair.tmemOps (X.tr h) ≤ n → endTime L X h ≤ stateTime L g d

/-- The thread layer's facts for the progress at the cluster barrier. -/
structure ClusterWaitFacts (L : Launch) (X : Execution) : Prop where
  /-- The time of a thread's state before its event `k` is fixed by its cluster-barrier
  operations before `k`: one, the wait's time; two, at least the roles' `setmaxnreg` time. -/
  state_time : ∀ {g k : Nat} {d : ThreadD}, g < L.threads → St L X g k = some (some d) →
    (((X.tr g).take k).countP PTX.isCluster = 1 → stateTime L g d = Progress.Time.clWaitT) ∧
    (((X.tr g).take k).countP PTX.isCluster = 2 → Progress.Time.regT ≤ stateTime L g d)
  /-- A thread's current time: with no cluster-barrier operation made, at most the arrival's
  time; with one, at most the wait's. -/
  end_time : ∀ {g : Nat}, g < L.threads →
    ((X.tr g).countP PTX.isCluster = 0 → endTime L X g ≤ Progress.Time.clArriveT) ∧
    ((X.tr g).countP PTX.isCluster = 1 → endTime L X g ≤ Progress.Time.clWaitT)
  /-- After a cluster-barrier operation the machine is at a state. -/
  live : ∀ {g k pc : Nat} {op : ClusterOp}, g < L.threads →
    X.get (g, k) = some ⟨pc, .cluster op⟩ → ∃ d, St L X g (k + 1) = some (some d)
  /-- Every cluster-barrier arrival is at PTX `clusterArrive_0`. -/
  arrive_pc : ∀ {g k pc : Nat} {rel al : Bool}, g < L.threads →
    X.get (g, k) = some ⟨pc, .cluster (.arrive rel al)⟩ → pc = Ref.Sites.clusterArrive_0
  /-- Every cluster-barrier wait is at PTX `clusterWait_0`. -/
  wait_pc : ∀ {g k pc : Nat} {al : Bool}, g < L.threads →
    X.get (g, k) = some ⟨pc, .cluster (.wait al)⟩ → pc = Ref.Sites.clusterWait_0

/-- The times around the cluster start barrier (`Sched.ClusterTimes`). -/
theorem ClusterWaitFacts.toTimes {L : Launch} {X : Execution} (hw : ClusterWaitFacts L X) :
    Sched.ClusterTimes (timed L) X Progress.Time.clArriveT Progress.Time.clWaitT Progress.Time.regT
      Ref.Sites.clusterArrive_0 Ref.Sites.clusterWait_0 :=
  ⟨hw.state_time, hw.end_time, hw.live, hw.arrive_pc, hw.wait_pc, by decide⟩

/-- The participant warps of named barrier `id`: warps 0-12 for barrier 2, and for statistics
barrier `statsId st k` the softmax warp `k + 4 st` and the correction warp `8 + k`. -/
@[expose] def BarGroup (id w : Nat) : Prop :=
  (id = 2 ∧ w < 13) ∨
    ∃ st k, st < 2 ∧ k < 4 ∧ id = statsId st k ∧ (w = k + 4 * st ∨ w = 8 + k)

/-- The thread layer's facts for the named-barrier waits. -/
structure BarWaitFacts (L : Launch) (X : Execution) : Prop where
  /-- After a named-barrier event the thread is at a state later than the one before it, or its
  machine has stopped: its run reaches undefined behaviour by local steps (`Frame.end_dead`; the
  softmax after `gen` when the exponent run rejects its inputs). -/
  after : ∀ {g j pc id : Nat} {cnt : Option Nat} {m : BarMode} {d : ThreadD}, g < L.threads →
    X.get (g, j) = some ⟨pc, .bar id cnt m⟩ → St L X g j = some (some d) →
      (∃ d', St L X g (j + 1) = some (some d') ∧ stateTime L g d < stateTime L g d') ∨
        St L X g (j + 1) = none
  /-- A lane of a thread's warp that has made no more events on a named barrier than the
  thread before its event there has not exited, and it is no later (`endTime`) than the
  thread's state before the event. -/
  lag_warp : ∀ {g y j pc id : Nat} {cnt : Option Nat} {m : BarMode} {d : ThreadD},
    g < L.threads → y < L.threads → SameWarp L g y →
    X.get (g, j) = some ⟨pc, .bar id cnt m⟩ → St L X g j = some (some d) →
    (X.tr y).countP (Execution.isBarId id) ≤ barOrd X g j id →
      (∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩) ∧ endTime L X y ≤ stateTime L g d
  /-- A participant lane of a thread's CTA that has made no more events on a named barrier than
  the thread before its `bar.sync` there has not exited, and it is no later (`endTime`) than
  the thread's state before the `bar.sync`. -/
  lag_sync : ∀ {g y j pc id : Nat} {cnt : Option Nat} {d : ThreadD},
    g < L.threads → y < L.threads → y / L.block = g / L.block → BarGroup id (warpOf L y) →
    X.get (g, j) = some ⟨pc, .bar id cnt .sync⟩ → St L X g j = some (some d) →
    (X.tr y).countP (Execution.isBarId id) ≤ barOrd X g j id →
      (∀ k pc', X.get (y, k) ≠ some ⟨pc', .exit⟩) ∧ endTime L X y ≤ stateTime L g d

/-- The thread layer's facts for the progress at the collective waits. -/
structure ProgressWaitFacts (L : Launch) (X : Execution) : Prop where
  reg : RegWaitFacts L X
  tc : TcWaitFacts L X
  tmem : TmemWaitFacts L X
  cluster : ClusterWaitFacts L X
  bar : BarWaitFacts L X

end
end PTX.Kernels.FlashAttn4Fwd.Proof

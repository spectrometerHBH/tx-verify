-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Interface.Steps
public import Kernels.FlashAttn4Fwd.Proof.Interface.StepsPolls
public import Kernels.FlashAttn4Fwd.Proof.Interface.Thread
public import Kernels.FlashAttn4Fwd.Proof.Support
public import Lemmas.Exec.Order.GuardSnoc
public import Lemmas.Hw.Step.BarArrival
public import Lemmas.Hw.Step.BulkWaitReady
public import Lemmas.Hw.Step.CommitOrderExtend
public import Lemmas.Hw.Step.CtaBarNamed
public import Lemmas.Hw.Step.DrainInOrder
public import Lemmas.Hw.Step.MmaDrainTmemA
public import Lemmas.Hw.Step.ReadSource
public import Lemmas.Hw.Step.RegIssue
public import Lemmas.Hw.Step.Released
public import Lemmas.Hw.Step.SetMaxNReg
public import Lemmas.Hw.Step.StoreDoneInOrder
public import Lemmas.Hw.Step.TcLoad
public import Lemmas.Hw.Step.TensorDrainInOrder
public import Lemmas.Hw.Tmem.AllocResult
public import Lemmas.Hw.Tmem.PairProtocol
public import Lemmas.V5.Frame
public import Lemmas.V5.Kernel.Next
public import Lemmas.V5.Progress.Bar
public import Lemmas.V5.Progress.Blocked

public section

/-! # FA4's ranks and the steps at its waits

The progress descent ranks FA4's obligations by the library's ranks (`Progress.rank`) of the site
tables' time (`stateTime`, `Thread/Roles.lean`): a pending thread at twice the time of its next
event (`endTime`), plus one while its last event blocks. Every wait steps the same way, by the
library (`Progress.mbar_at_steps` at an mbarrier poll, `Progress.earlier_steps` and
`Progress.same_trace_steps` at a blocking last event); only its blocker differs. The extensions they
build perform no commit arrive-on, so FA4's assumptions keep their constraints
(`asms_wfInOrder`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Progress

open PTX PTX.PCC MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- FA4's assumptions keep their well-formedness constraints under every extension of a
consistent execution that performs its commit arrive-ons in issue order. Only the commit-order
assumption constrains executions (`Assumption.commitPerformedAt_extend`). -/
theorem asms_wfInOrder {L : Launch} {mem0 : Mem0} :
    Assumption.WfInOrder (fun _ => true) L kernel mem0 asms := by
  intro X Y hX hle hord a ha
  have hwf := hX.asm a ha
  simp only [asms, Assumptions.all, List.mem_cons, List.not_mem_nil, or_false] at ha
  repeat' rcases ha with rfl | ha
  all_goals first
    | trivial
    | exact Assumption.commitPerformedAt_extend (fun _ _ => rfl) hwf hX.tcCommit hle hord

/-- The step lemmas' form of `asms_wfInOrder`: the extensions that add no read. -/
theorem asms_wfStep {L : Launch} {mem0 : Mem0} :
    Assumption.WfStep (fun _ => true) L kernel mem0 asms :=
  asms_wfInOrder.step

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Progress

/-! # Every mbarrier poll site is in a slot or the tail

The time of every state whose next event is an mbarrier poll is at least `Time.base`: each poll
site is timed in a slot of an item or in the tail (`wait_base_le`). So a thread at a poll has
time at least 2, as `Progress.mbar_at_steps asms_wfStep` needs. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Progress

open PTX Time PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

theorem base_le_slotTime {n i s o : Nat} : base ≤ slotTime n i s o := by
  unfold slotTime; omega

/-- **Every poll site is timed at least at `base`.** -/
theorem wait_base_le (L : Launch) (g : Nat) {d : ThreadD} (hk : nextKind d = .wait) :
    base ≤ stateTime L g d := by
  rcases d with p | r
  · cases hs : p.site <;> simp [nextKind, prologueKind, hs] at hk
  · cases r with
    | idle s => cases hs : s.site <;> simp [nextKind, idleKind, hs] at hk
    | loader d =>
      simp only [stateTime, Time.loader]
      cases hs : d.site <;> simp [nextKind, loaderKind, hs] at hk <;>
        simp only [loaderUse, tailTime] <;> exact base_le_slotTime
    | mma d =>
      simp only [stateTime, Time.mma]
      cases hs : d.site <;> simp [nextKind, mmaKind, hs] at hk <;>
        simp only [mmaTail, tailTime, mmaAt] <;> (try split_ifs) <;> exact base_le_slotTime
    | store d =>
      simp only [stateTime, Time.store]
      cases hs : d.site <;> simp [nextKind, storeKind, hs] at hk
      simp only [storeAt]
      exact base_le_slotTime
    | softmax d =>
      simp only [stateTime, Time.softmax]
      cases hs : d.site with
      | statsW k =>
        obtain ⟨k, hk4⟩ := k
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
          simp only [tailTime] <;> exact base_le_slotTime
      | sW lp => exact base_le_slotTime
      | _ => simp [nextKind, softmaxKind, hs] at hk
    | corr d =>
      simp only [stateTime, Time.correction]
      cases hs : d.site <;> simp [nextKind, corrKind, hs] at hk <;>
        simp only [tailTime] <;> exact base_le_slotTime

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Progress

/-! # Progress at the mbarrier polls

A released pending thread whose next event is an mbarrier poll (`nextKind d = .wait`) is at a
wait whose blockers are earlier than itself (`polls_of`), given that every such thread of a
maximal execution polls an object with a blocker when the object is not ready (`PollsBlocked`).
`Progress.mbarAt_of` turns that into an `MbarAt` with the blocker time one below the thread's, and
every poll site is timed at least at `Time.base` (`wait_base_le`).

`PollsBlocked` is proved outside the layers (`Polls/Waits.lean`), from the thread layer's
`ProgressPolls` and the protocols' blocker exports (`Protocol/*Blocked.lean`), one wait class per
site: the loader's empty waits and drain, the MMA warp's ring-full, P-ready, second P-ready and
handshake waits, the softmax S-full and credit waits, the correction's O-full and staging-free
waits, the store warp's staged waits. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- **Every released pending thread at an mbarrier poll of a maximal execution polls an object
with a blocker when the object is not ready.** -/
@[expose] def PollsBlocked (L : Launch) (mem0 : Mem0) : Prop :=
  ∀ X g d, Maximal L kernel asms mem0 X → Frame.Pending L X g → Step.Released L X g →
    St L X g (X.tr g).length = some (some d) → nextKind d = .wait →
      Progress.PollBlocked (timed L) X g

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **A released pending thread at an mbarrier poll is at a wait whose blockers are
earlier.** -/
theorem polls_of (hP : PollsBlocked L mem0) (hmax : Maximal L kernel asms mem0 X) {g : Nat}
    (hp : Frame.Pending L X g) (hrel : Step.Released L X g) {d : ThreadD}
    (hσ : St L X g (X.tr g).length = some (some d)) (hk : nextKind d = .wait) :
    ∃ b, Progress.MbarAt (timed L) mem0 X g b ∧ b < endTime L X g ∧ 2 ≤ endTime L X g := by
  have ht := wait_base_le L g hk
  rw [← endTime_of hσ] at ht
  exact ⟨_, Progress.mbarAt_of (hP X g d hmax hp hrel hσ hk),
    by simp only [Time.base] at ht; omega, by simp only [Time.base] at ht; omega⟩

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Progress

/-! # The next event of a released pending thread: plain events, reads and the exit

A pending thread of a safe execution has a run that ends in a state (`Frame.run_some`), and by
local steps its machine reaches a concrete state whose template is undefined behaviour or of the
kind of its site (`NextFacts.fire`, `next_fire`). A template of undefined behaviour is performed
(`Descent.ub_steps_q`). The extensions keep the commit-order assumption's constraint, since
they perform no commit arrive-on (`asms_wfInOrder`, `Assumption.WfStep.quiet`).

* A fence or a bulk commit uses no mbarrier object, no Tensor Core and no memory
  (`quiet_next_steps`, through `Descent.quiet_steps_q`, given the order of the conflicts
  at the bytes that are read).
* A store to shared memory without release semantics and the exit are outside the asynchronous
  instructions (`store_next_steps`, `exit_next_steps`, `Step.plain_counted_extension`); a store
  follows no allocation request of lane 0 of a recorded warp request (`NextFacts.alloc_next`:
  after its request, lane 0 is at the address store), so the allocator's result rule holds.
* The allocation's store of its address writes column 0, which every recorded allocation
  returns (`NextSafe.alloc_base`, `allocStore_next_steps`).
* A read of shared memory takes, at each byte, a source that no write it sees hides
  (`read_next_steps`, `Step.read_source_counted_extension`).

Beside the thread facts (`NextFacts`), the classes use three facts of the execution as a whole
(`NextSafe`): the conflicting accesses at the bytes that are read are ordered, every Tensor
Memory write leaves a 4-byte word, and every recorded allocation returns column 0. The root
proves them from the safety goal (`ProgressNextGlue.lean`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Progress

open PTX PTX.PCC PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- **The facts of the execution as a whole that the classes of a released pending thread
use**: the conflicting accesses at the bytes that are read are ordered, every Tensor Memory write
leaves a 4-byte word in its cell, and every recorded allocation returns column 0. -/
structure NextSafe (L : Launch) (X : Execution) : Prop where
  /-- The conflicting accesses at the bytes that are read are ordered. -/
  reads : ReadsOrdered L X
  /-- Every Tensor Memory write leaves a 4-byte word in its cell. -/
  words : ∀ s cell v, TcMma.Wrote L asms X s cell v → v.bytes = 4
  /-- Every recorded allocation returns column 0. -/
  alloc_base : ∀ (i : EvId) (pc : Nat) (grp : CtaGroup) (dst : Option Loc) (n cta : Nat)
    (x : Tmem.Pair.Requests) (base : Nat),
    X.get i = some ⟨pc, .tc (.resource grp dst (.alloc n))⟩ → x ∈ X.tmemHistory cta →
    x.own.event L 0 = i → x.action = .alloc n base → base = 0

/-- What the classes of a released pending thread use of a maximal execution. -/
structure NextCtx (L : Launch) (mem0 : Mem0) (X : Execution) : Prop where
  max : Maximal L kernel asms mem0 X
  safe : ¬ Unsafe L kernel asms mem0 X
  facts : NextFacts L X
  whole : NextSafe L X
  guard : SyncGuarded L kernel X
  no_release : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → a.release = false
  no_release_rmw : ∀ e pc a o n, X.get e = some ⟨pc, .rmw a o n⟩ → a.release = false
  no_fence : ∀ e sem s, ¬ X.ThreadFence e sem s
  layout : TcMma.LayoutInjective X

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The step of a released pending thread. -/
abbrev ThreadSteps (L : Launch) (mem0 : Mem0) (X : Execution) (g : Nat) : Prop :=
  Progress.Steps (timed L) mem0 X (.thread g)

theorem NextCtx.noUb (hc : NextCtx L mem0 X) : ¬ HasUb X := fun h => hc.safe (.inl h)

/-- The event of lane 0 of a recorded warp request is made by lane 0 of its warp. -/
theorem laneOf_event_zero (hX : Consistent L kernel asms mem0 X) {cta : Nat}
    {x : Tmem.Pair.Requests} (hx : x ∈ X.tmemHistory cta) : laneOf L (x.own.event L 0).1 = 0 := by
  obtain ⟨-, hw, -⟩ := ((hX.tmemPair.1 cta).1 x hx).2.2
  simp only [laneOf, Tmem.Pair.WarpRequest.event, Fin.val_zero, Nat.add_zero]
  rw [show x.own.cta * L.block + x.own.warp * 32 = x.own.warp * 32 + L.block * x.own.cta by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show x.own.warp * 32 < L.block by omega),
    Nat.mul_mod_left]

/-- A thread at a state of a kind other than a warp collective has made an event: its machine
starts at the prologue's first shuffle. -/
theorem ne_nil_of_kind {g : Nat} {d : ThreadD}
    (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (hk : nextKind d ≠ .warp) :
    X.tr g ≠ [] := by
  intro h0
  have h0' : Frame.stateAt (code L) X g (X.tr g).length = some (some (.inl ⟨.shfl0⟩)) := by
    rw [h0]
    exact Frame.stateAt_zero
  rw [h0'] at hσ
  cases hσ
  exact hk rfl

/-- **The next event of a released pending thread**: its run ends in a state, from which local
steps reach a concrete state of its machine state whose template is undefined behaviour or of
its site's kind. -/
theorem next_fire (hc : NextCtx L mem0 X) {g : Nat} (hp : Frame.Pending L X g) {d : ThreadD}
    (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d)) :
    ∃ t t1 m, Run kernel asms L g {} (X.tr g) (some t) ∧
      Relation.ReflTransGen (Tau kernel asms L g) t t1 ∧ (code L g).AtD d t1 ∧
      out kernel asms L g t1 = .ev m ∧ ((∃ f, m = .ub f) ∨ KindTmpl (nextKind d) m) := by
  obtain ⟨t, hrun⟩ := Frame.run_some hc.max.1 hc.noUb hp
  obtain ⟨t1, m, hl, hat, hout, hm⟩ := hc.facts.fire hp.1 hσ hrun
  exact ⟨t, t1, m, hrun, hl, hat, hout, hm⟩

/-- An extension by one appended event keeps the assumptions' constraints. -/
theorem snoc_wf (hX : Consistent L kernel asms mem0 X) {g : Nat} {e : Event}
    {r : Nat → Option AsyncCopy.Ref} : ∀ a ∈ asms, a.wf L mem0 (X.snoc g e r) :=
  asms_wfInOrder _ _ hX le_snoc (Execution.notifiedInOrder_of_eq rfl)

/-- **A released pending thread at a site of kind `k`** (not a warp collective) steps when it
steps at every template of kind `k` its machine reaches by local steps; a template of undefined
behaviour is performed (`Descent.ub_steps_q`). -/
theorem next_class (hc : NextCtx L mem0 X) {g : Nat} {o : Descent.Obligation}
    (hp : Frame.Pending L X g) {d : ThreadD}
    (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d)) {k : NextKind}
    (hk : nextKind d = k) (hkw : k ≠ .warp) (hrel : Step.Released L X g)
    (h : Consistent L kernel asms mem0 X → X.tr g ≠ [] → ∀ t t1 m,
      Run kernel asms L g {} (X.tr g) (some t) → Relation.ReflTransGen (Tau kernel asms L g) t t1 →
      out kernel asms L g t1 = .ev m → KindTmpl k m → Progress.Steps (timed L) mem0 X o) :
    Progress.Steps (timed L) mem0 X o := by
  have hne := ne_nil_of_kind hσ (by rw [hk]; exact hkw)
  obtain ⟨t, t1, m, hrun, hl, -, hout, hm⟩ := next_fire hc hp hσ
  rw [hk] at hm
  rcases hm with ⟨f, rfl⟩ | hm
  · exact Descent.ub_steps_q asms_wfStep.wfQuiet hc.max.1 hp.1 hne hrel hrun hl hout
  · exact h hc.max.1 hne t t1 m hrun hl hout hm

/-- **A released pending thread at its exit steps**: it exits. -/
theorem exit_next_steps (hc : NextCtx L mem0 X) {g : Nat} (hp : Frame.Pending L X g)
    {d : ThreadD} (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hk : nextKind d = .exit) (hrel : Step.Released L X g) : ThreadSteps L mem0 X g := by
  refine next_class hc hp hσ hk (by decide) hrel fun hX hne t t1 m hrun hl hout hm => ?_
  rcases hm with rfl
  · exact .inl (Step.plain_counted_extension hX hp.1 (.inl hne) hrel hrun hl (o := none)
      (e := ⟨t1.pc, .exit⟩) ⟨_, hout, rfl, rfl⟩ trivial rfl
      (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl
      (hX.tmemPairResult.snoc_not_wr nofun) (snoc_wf hX))

/-- **A released pending thread at a fence or a bulk commit steps.** -/
theorem quiet_next_steps (hc : NextCtx L mem0 X) {g : Nat} (hp : Frame.Pending L X g)
    {d : ThreadD} (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hk : nextKind d = .quiet) (hrel : Step.Released L X g) : ThreadSteps L mem0 X g := by
  have hX := hc.max.1
  have hne := ne_nil_of_kind hσ (by rw [hk]; decide)
  obtain ⟨t, t1, m, hrun, hl, -, hout, hm⟩ := next_fire hc hp hσ
  rw [hk] at hm
  have hq := fun {m : Tmpl} {k : Kind} {u : TState} (hout : out kernel asms L g t1 = .ev m)
      (hf : Fires t1.pc m ⟨t1.pc, k⟩ (some u))
      (hk : (∃ f s, k = .fenceProxy f s) ∨ k = .fenceMbarInit ∨ (∃ q r, k = .clcQuery q r) ∨
        k = .bulkCommit) =>
    Descent.quiet_steps_q (Obl := Descent.Obl L) (rank := Progress.rank (timed L))
      (o := .thread g)
      asms_wfStep.wfQuiet hX hc.whole.reads hc.guard hc.no_release hc.no_release_rmw hc.no_fence
      hp.1 (.inl hne) hrel hrun hl hout hf hk
  rcases hm with ⟨f, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact Descent.ub_steps_q asms_wfStep.wfQuiet hX hp.1 hne hrel hrun hl hout
  · exact hq hout ⟨rfl, rfl⟩ (.inl ⟨_, _, rfl⟩)
  · exact hq hout ⟨rfl, rfl⟩ (.inr (.inl rfl))
  · exact hq hout ⟨rfl, rfl⟩ (.inr (.inr (.inr rfl)))

/-- **A released pending thread at a store to shared memory steps.** -/
theorem store_next_steps (hc : NextCtx L mem0 X) {g : Nat} (hp : Frame.Pending L X g)
    {d : ThreadD} (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hk : nextKind d = .store) (hrel : Step.Released L X g) : ThreadSteps L mem0 X g := by
  refine next_class hc hp hσ hk (by decide) hrel fun hX hne t t1 m hrun hl hout hm => ?_
  rcases hm with ⟨a, bs, u, rfl, hr⟩
  -- the thread's last event is no allocation request of lane 0: after one, lane 0 is at the
  -- address store
  have hres : Tmem.Pair.ResultOk L (X.snoc g ⟨t1.pc, .wr a bs⟩ (fun _ => none)) :=
    hX.tmemPairResult.snoc_last fun _ _ _ _ hget cta x hx hwi => by
      rcases hc.facts.alloc_next hp.1 hget hσ with h | h
      · rw [hk] at h
        cases h
      · have h0 := laneOf_event_zero hX hx
        rw [hwi] at h0
        exact h h0
  exact .inl (Step.plain_counted_extension hX hp.1 (.inl hne) hrel hrun hl (o := some u)
    (e := ⟨t1.pc, .wr a bs⟩) ⟨_, hout, rfl, rfl⟩ hr (by simp [Kind.isTma, hr])
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl
    hres (snoc_wf hX))

/-- **A released pending thread at the allocation's address store steps**: it writes column 0,
the column every recorded allocation returns. -/
theorem allocStore_next_steps (hc : NextCtx L mem0 X) {g : Nat} {o : Descent.Obligation}
    (hp : Frame.Pending L X g)
    {d : ThreadD} (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hk : nextKind d = .allocStore) (hrel : Step.Released L X g) :
    Progress.Steps (timed L) mem0 X o := by
  refine next_class hc hp hσ hk (by decide) hrel fun hX hne t t1 m hrun hl hout hm => ?_
  rcases hm with ⟨dst, u, rfl⟩
  let e : Event := ⟨t1.pc, .wr { loc := dst, size := 4 }
    (Value.bits 32 (BitVec.ofNat 64 0)).toBytes⟩
  have hres : Tmem.Pair.ResultOk L (X.snoc g e (fun _ => none)) := by
    apply hX.tmemPairResult.snoc
    intro pc a bs he _ pc' grp dst' n hget cta x base hx hwi hwa
    simp only [e, Event.mk.injEq, Kind.wr.injEq] at he
    obtain ⟨-, -, rfl⟩ := he
    rw [hc.whole.alloc_base _ pc' grp dst' n cta x base hget hx hwi hwa]
  exact .inl (Step.plain_counted_extension hX hp.1 (.inl hne) hrel hrun hl (o := some u)
    (e := e) ⟨_, hout, 0, by decide, rfl, rfl⟩ rfl (by simp [e, Kind.isTma])
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ h => by cases h) rfl
    hres (snoc_wf hX))

/-- **A released pending thread at a read of shared memory steps.** -/
theorem read_next_steps (hc : NextCtx L mem0 X) {g : Nat} (hp : Frame.Pending L X g)
    {d : ThreadD} (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hk : nextKind d = .read) (hrel : Step.Released L X g) : ThreadSteps L mem0 X g := by
  refine next_class hc hp hσ hk (by decide) hrel fun hX hne t t1 m hrun hl hout hm => ?_
  rcases hm with ⟨a, k, rfl⟩
  · exact .inl (Step.read_source_counted_extension hX hp.1 hne hrel hrun hl hout
      (fun _ _ _ => snoc_wf hX) hc.guard)

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Progress

/-! # Progress at an mbarrier event, an issue or a cluster barrier operation

A released pending thread performs its next event when it is

* an mbarrier initialization or arrival, with the object's checked record of it
  (`init_next_steps`, `arrive_next_steps`, through `Descent.object_steps_q`): the record
  carries the transition's reply or its fault, so no readiness of the object is needed;
* the issue of a tensor copy or a tensor store (`tensorLoad_next_steps`,
  `tensorStore_next_steps`, `Step.issue_counted_extension_reads`): the copy's effects are
  independent observations, none at issue;
* an MMA or a commit of one lane (`mma_next_steps`, `commit_next_steps`,
  `Step.tc_counted_extension_reads`): the completion and the deliveries are asynchronous
  obligations of their own;
* a cluster barrier operation (`cluster_next_steps`, `Step.cluster_counted_extension`).

The safe prefix these extensions need is the order of the conflicts at the bytes that are read
(`NextSafe.reads`); none of them performs a commit arrive-on. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Progress

open PTX AsyncCopy MBarrier PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {L : Launch} {mem0 : Mem0} {X : Execution}

variable (hc : NextCtx L mem0 X) {g : Nat} (hp : Frame.Pending L X g) {d : ThreadD}
include hc hp

/-- **A released pending thread at an mbarrier initialization steps.** -/
theorem init_next_steps (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hk : nextKind d = .init) (hrel : Step.Released L X g) : ThreadSteps L mem0 X g := by
  refine next_class hc hp hσ hk (by decide) hrel fun hX hne t t1 m hrun hl hout hm => ?_
  rcases hm with ⟨l, c, u, rfl⟩
  · refine Descent.object_steps_q asms_wfStep.wfQuiet hX hc.whole.reads hc.guard
      hc.no_release hc.no_release_rmw hc.no_fence hp.1 (.inl hne) hrel hrun hl hout ⟨rfl, rfl⟩
      (.inr ⟨l, c, rfl⟩) (mb := l)
      (act := .init c) (fun _ _ h => by cases h) fun l' => ?_
    by_cases h : l' = l
    · subst h
      simp [objectAction, snoc_get_new]
    · simp [objectAction, snoc_get_new, h, Ne.symm h]

/-- **A released pending thread at an mbarrier arrival steps.** -/
theorem arrive_next_steps (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hk : nextKind d = .arrive) (hrel : Step.Released L X g) : ThreadSteps L mem0 X g := by
  refine next_class hc hp hσ hk (by decide) hrel fun hX hne t t1 m hrun hl hout hm => ?_
  rcases hm with ⟨l, tx, u, c, rl, sc, rfl⟩
  · refine Descent.object_steps_q asms_wfStep.wfQuiet hX hc.whole.reads hc.guard
      hc.no_release hc.no_release_rmw hc.no_fence hp.1 (.inl hne) hrel hrun hl hout ⟨rfl, rfl⟩
      (.inl ⟨l, tx, c, rl, sc, rfl⟩) (mb := l) (act := .arrive c tx) (fun _ _ h => by cases h)
      fun l' => ?_
    by_cases h : l' = l
    · subst h
      simp [objectAction, snoc_get_new]
    · simp [objectAction, snoc_get_new, h, Ne.symm h]

/-- **A released pending thread at a tensor copy issue steps.** -/
theorem tensorLoad_next_steps (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hk : nextKind d = .tensorLoad) (hrel : Step.Released L X g) : ThreadSteps L mem0 X g := by
  refine next_class hc hp hσ hk (by decide) hrel fun hX hne t t1 m hrun hl hout hm => ?_
  rcases hm with ⟨a, s, u, rfl⟩
  · exact .inl (Step.issue_counted_extension_reads hX hc.whole.reads hp.1 hne hrel hrun hl
      (e := ⟨t1.pc, .tensorIssue a s⟩) (o := some u) ⟨_, hout, rfl, rfl⟩ (.inl ⟨a, s, rfl⟩)
      (snoc_wf hX)
      (hc.guard.snoc hc.no_release hc.no_release_rmw hc.no_fence (fun _ _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))

/-- **A released pending thread at a tensor store issue steps.** -/
theorem tensorStore_next_steps (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hk : nextKind d = .tensorStore) (hrel : Step.Released L X g) : ThreadSteps L mem0 X g := by
  refine next_class hc hp hσ hk (by decide) hrel fun hX hne t t1 m hrun hl hout hm => ?_
  rcases hm with ⟨a, s, u, rfl⟩
  · exact .inl (Step.issue_counted_extension_reads hX hc.whole.reads hp.1 hne hrel hrun hl
      (e := ⟨t1.pc, .tensorStore a s⟩) (o := some u) ⟨_, hout, rfl, rfl⟩
      (.inr (.inl ⟨a, s, rfl⟩)) (snoc_wf hX)
      (hc.guard.snoc hc.no_release hc.no_release_rmw hc.no_fence (fun _ _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))

/-- **A released pending thread at an MMA steps.** -/
theorem mma_next_steps (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hk : nextKind d = .mma) (hrel : Step.Released L X g) : ThreadSteps L mem0 X g := by
  refine next_class hc hp hσ hk (by decide) hrel fun hX hne t t1 m hrun hl hout hm => ?_
  rcases hm with ⟨dc, s, acc, ms, u, rfl⟩
  · exact .inl (Step.tc_counted_extension_reads hX hc.whole.reads hp.1 hne hrel hrun hl
      (o := some u) ⟨_, hout, rfl, rfl⟩ rfl (snoc_wf hX)
      (hc.guard.snoc hc.no_release hc.no_release_rmw hc.no_fence (fun _ _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))

/-- **A released pending thread at a commit steps.** -/
theorem commit_next_steps (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hk : nextKind d = .commit) (hrel : Step.Released L X g) : ThreadSteps L mem0 X g := by
  refine next_class hc hp hσ hk (by decide) hrel fun hX hne t t1 m hrun hl hout hm => ?_
  rcases hm with ⟨s, u, rfl⟩
  · exact .inl (Step.tc_counted_extension_reads hX hc.whole.reads hp.1 hne hrel hrun hl
      (o := some u) ⟨_, hout, rfl, rfl⟩ rfl (snoc_wf hX)
      (hc.guard.snoc hc.no_release hc.no_release_rmw hc.no_fence (fun _ _ h => by cases h)
        (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))

/-- **A released pending thread at a cluster barrier operation steps.** -/
theorem cluster_next_steps (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hk : nextKind d = .cluster) (hrel : Step.Released L X g) : ThreadSteps L mem0 X g := by
  refine next_class hc hp hσ hk (by decide) hrel fun hX hne t t1 m hrun hl hout hm => ?_
  rcases hm with ⟨op, u, rfl⟩
  · exact .inl (Step.cluster_counted_extension hX hp.1 hne hrel (snoc_wf hX) hrun hl
      (o := some u) ⟨_, hout, rfl, rfl⟩)

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Progress

/-! # Progress at a Tensor Memory load or store, their waits and a bulk-group wait

* A released pending thread whose next event is a Tensor Memory load issues it, each slot
  returning the value the last write of its cell left (`Step.loadVals`): the MMAs' output
  layouts are injective, so that value is unique (`NextCtx.layout`), and every write leaves a
  4-byte word (`NextSafe.words`). The load's implicit wait, a Tensor Memory store and its
  wait are warp-collective `tcgen05` events appended as they are: they write no memory and keep
  the Tensor Core read obligation (`tcLoad_next_steps`, `tcStore_next_steps`).
* A store warp lane at a bulk-group wait performs the wait
  (`Step.BulkWait.bulk_wait_counted_extension`, `bulkWait_next_steps`); while a tensor store it
  observes is not complete, the wait is not ready and the thread is blocked (`bulkWait_steps` in
  `Progress/Collective.lean`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **A released pending thread at a Tensor Memory load or its wait steps.** -/
theorem tcLoad_next_steps (hc : NextCtx L mem0 X) {g : Nat} (hp : Frame.Pending L X g)
    {d : ThreadD} (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hk : nextKind d = .tcLoad) (hrel : Step.Released L X g) : ThreadSteps L mem0 X g := by
  refine next_class hc hp hσ hk (by decide) hrel fun hX hne t t1 m hrun hl hout hm => ?_
  rcases hm with ⟨a, n, sh, k, rfl⟩ | ⟨u, rfl⟩
  · refine .inl (Step.tc_load_counted_extension hX hp.1 hne hrel hrun hl
      (o := some (k (Step.loadVals L asms X g sh a n)))
      ⟨_, hout, _, Step.loadVals_length, rfl, rfl⟩ ?_ (snoc_wf hX))
    intro j v hj hv
    rw [Step.loadVals_length] at hj
    refine ⟨Step.loadVals_spec hX hc.guard hc.layout hj hv, ?_⟩
    obtain ⟨s, hs, -⟩ := hv
    exact hc.whole.words _ _ _ hs
  · exact .inl (Step.tccoll_counted_extension hX hp.1 (.inl hne) hrel hrun hl (o := some u)
      ⟨_, hout, rfl, rfl⟩ rfl (hX.tmemPairResult.snoc_not_wr nofun) (hX.tcRead_snoc_tc nofun)
      (snoc_wf hX))

/-- **A released pending thread at a Tensor Memory store or its wait steps.** -/
theorem tcStore_next_steps (hc : NextCtx L mem0 X) {g : Nat} (hp : Frame.Pending L X g)
    {d : ThreadD} (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hk : nextKind d = .tcStore) (hrel : Step.Released L X g) : ThreadSteps L mem0 X g := by
  refine next_class hc hp hσ hk (by decide) hrel fun hX hne t t1 m hrun hl hout hm => ?_
  rcases hm with ⟨a, vs, sh, u, rfl⟩ | ⟨u, rfl⟩
  · exact .inl (Step.tccoll_counted_extension hX hp.1 (.inl hne) hrel hrun hl (o := some u)
      ⟨_, hout, rfl, rfl⟩ rfl (hX.tmemPairResult.snoc_not_wr nofun) (hX.tcRead_snoc_tc nofun)
      (snoc_wf hX))
  · exact .inl (Step.tccoll_counted_extension hX hp.1 (.inl hne) hrel hrun hl (o := some u)
      ⟨_, hout, rfl, rfl⟩ rfl (hX.tmemPairResult.snoc_not_wr nofun) (hX.tcRead_snoc_tc nofun)
      (snoc_wf hX))

/-- **A released pending thread at a bulk-group wait steps**: it performs the wait. -/
theorem bulkWait_next_steps (hc : NextCtx L mem0 X) {g : Nat} (hp : Frame.Pending L X g)
    {d : ThreadD} (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hk : nextKind d = .bulkWait) (hrel : Step.Released L X g) : ThreadSteps L mem0 X g := by
  refine next_class hc hp hσ hk (by decide) hrel fun hX hne t t1 m hrun hl hout hm => ?_
  rcases hm with ⟨mode, n, u, rfl⟩
  exact .inl (Step.BulkWait.bulk_wait_counted_extension hX hp.1 hne hrel (snoc_wf hX) hrun hl
    (u := u) ⟨_, hout, rfl, rfl⟩)

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Progress

/-! # Progress at a named barrier, a register request or a paired Tensor Memory operation

A released pending thread whose next event is one of these collective operations performs it:
each is appended to the thread's own trace, whether or not the operation can return yet. The
thread is then blocked at it, and that wait steps by its blocker (`blocked_steps`).

* A named-barrier arrival, `bar.sync` or `bar.arrive` (`bar_next_steps`,
  `Step.barArrival_counted_extension`).
* A register request (`reg_next_steps`, `Step.reg_issue_counted_extension`): the thread has made
  none and its last event is the prologue's cluster wait (`NextFacts.reg_entry`), which a
  released thread has recorded.
* An allocation request, relinquishment or deallocation (`tmem_next_steps`,
  `Step.tccoll_counted_extension`): a warp-collective `tcgen05` event, which writes no memory and
  is no Tensor Memory load. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **A released pending thread at a named-barrier arrival steps.** -/
theorem bar_next_steps (hc : NextCtx L mem0 X) {g : Nat} (hp : Frame.Pending L X g)
    {d : ThreadD} (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hk : nextKind d = .bar) (hrel : Step.Released L X g) : ThreadSteps L mem0 X g := by
  refine next_class hc hp hσ hk (by decide) hrel fun hX hne t t1 m hrun hl hout hm => ?_
  rcases hm with ⟨id, u, c, md, rfl⟩
  · exact .inl (Step.barArrival_counted_extension hX hp.1 (.inl hne) hrel (snoc_wf hX) hrun hl
      (o := some u) ⟨_, hout, rfl, rfl⟩)

/-- **A released pending thread at a register request steps.** -/
theorem reg_next_steps (hc : NextCtx L mem0 X) {g : Nat} (hp : Frame.Pending L X g)
    {d : ThreadD} (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hk : nextKind d = .reg) (hrel : Step.Released L X g) : ThreadSteps L mem0 X g := by
  have hX := hc.max.1
  have hne := ne_nil_of_kind hσ (by rw [hk]; decide)
  obtain ⟨⟨pc, op, hlast⟩, hno⟩ := hc.facts.reg_entry hp.1 hσ hk
  obtain ⟨t, t1, m, hrun, hl, -, hout, hm⟩ := next_fire hc hp hσ
  rw [hk] at hm
  rcases hm with ⟨f, rfl⟩ | ⟨inc, n, u, rfl⟩
  · exact Descent.ub_steps_q asms_wfStep.wfQuiet hX hp.1 hne hrel hrun hl hout
  · exact .inl (Step.reg_issue_counted_extension (inst := 0) hX hp.1 hlast hrel.ready
      (fun j pc' inc' n' inst' => hno j pc' inc' n' inst') hrun hl (o := some u)
      ⟨_, hout, 0, rfl, rfl⟩ (snoc_wf hX))

/-- **A released pending thread at a paired Tensor Memory operation steps.** -/
theorem tmem_next_steps (hc : NextCtx L mem0 X) {g : Nat} (hp : Frame.Pending L X g)
    {d : ThreadD} (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hk : nextKind d = .tmem) (hrel : Step.Released L X g) : ThreadSteps L mem0 X g := by
  refine next_class hc hp hσ hk (by decide) hrel fun hX hne t t1 m hrun hl hout hm => ?_
  rcases hm with ⟨grp, dst, act, u, rfl⟩
  · exact .inl (Step.tccoll_counted_extension hX hp.1 (.inl hne) hrel hrun hl (o := some u)
      ⟨_, hout, rfl, rfl⟩ rfl (hX.tmemPairResult.snoc_not_wr nofun)
      (hX.tcRead_snoc_tc fun _ _ _ h => by cases h) (snoc_wf hX))

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Progress

/-! # A released pending thread performs its next event

The kind of a released pending thread's next event (`nextKind`) picks its class: an mbarrier
initialization or arrival, a tensor copy or store issue, an MMA, a commit, a cluster barrier
operation (`NextIssue.lean`), a Tensor Memory load or store or their waits, a bulk-group wait
(`NextTc.lean`), a named-barrier arrival, a register request, a paired Tensor Memory operation
(`NextColl.lean`), a fence or bulk commit, a store, the allocation's address store, a read, the
exit (`NextFire.lean`). Each is performed (`next_steps`).

The other kinds (`NextKind.Rest`) are classes of their own: the mbarrier polls, which step by
their blockers' times (`MbarAt`), and the warp collectives (shuffle, election, warp barrier,
vote), which every lane of the warp performs together. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The kinds of next events whose classes are not in `next_steps`: an mbarrier poll and a warp
collective. -/
@[expose] def _root_.PTX.Kernels.FlashAttn4Fwd.Proof.NextKind.Rest : NextKind → Prop
  | .wait | .warp => True
  | _ => False

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **A released pending thread whose next event is of a kind outside `NextKind.Rest`
steps.** -/
theorem next_steps (hc : NextCtx L mem0 X) {g : Nat} (hp : Frame.Pending L X g) {d : ThreadD}
    (hσ : Frame.stateAt (code L) X g (X.tr g).length = some (some d))
    (hrel : Step.Released L X g) (hr : ¬ (nextKind d).Rest) : ThreadSteps L mem0 X g := by
  cases hk : nextKind d with
  | wait | warp => rw [hk] at hr; exact (hr trivial).elim
  | bar => exact bar_next_steps hc hp hσ hk hrel
  | reg => exact reg_next_steps hc hp hσ hk hrel
  | tmem => exact tmem_next_steps hc hp hσ hk hrel
  | cluster => exact cluster_next_steps hc hp hσ hk hrel
  | init => exact init_next_steps hc hp hσ hk hrel
  | arrive => exact arrive_next_steps hc hp hσ hk hrel
  | tensorLoad => exact tensorLoad_next_steps hc hp hσ hk hrel
  | tensorStore => exact tensorStore_next_steps hc hp hσ hk hrel
  | mma => exact mma_next_steps hc hp hσ hk hrel
  | commit => exact commit_next_steps hc hp hσ hk hrel
  | bulkWait => exact bulkWait_next_steps hc hp hσ hk hrel
  | tcLoad => exact tcLoad_next_steps hc hp hσ hk hrel
  | tcStore => exact tcStore_next_steps hc hp hσ hk hrel
  | read => exact read_next_steps hc hp hσ hk hrel
  | quiet => exact quiet_next_steps hc hp hσ hk hrel
  | store => exact store_next_steps hc hp hσ hk hrel
  | allocStore => exact allocStore_next_steps hc hp hσ hk hrel
  | exit => exact exit_next_steps hc hp hσ hk hrel

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Progress

/-! # Progress at a register request

A pending thread whose last event is a `setmaxnreg` that not every lane of its warp has matched
(`RegWait`, DEP-SETMAXNREG-RENDEZVOUS) steps (`reg_steps`). In a safe execution some lane of the
warp has no matching request (`Step.missing_member_lane`). Two requests of lanes of one warp match
(`RegMatch`), so that lane has made no request at all, and so it has not exited (`RegExit`): it is
pending. Both premises follow from the safety layer's `Safety.RegFacts`. It is at a state no later
than the requests' time (`RegWaitFacts.before`), while the blocked thread is after it
(`RegWaitFacts.after`), so the lane ranks below the blocked thread. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- Two register requests of lanes of one warp match: each is its thread's first, at its warp's
site, with its warpgroup's direction and count (`Safety.RegFacts.request`). -/
@[expose] def RegMatch (L : Launch) (X : Execution) : Prop :=
  ∀ {e f : EvId} {pc pc' n n' inst inst' : Nat} {inc inc' : Bool}, e.1 < L.threads →
    f.1 < L.threads → SameWarp L e.1 f.1 → SetMaxNReg.Request X e pc inc n inst →
    SetMaxNReg.Request X f pc' inc' n' inst' → SetMaxNReg.SameRequest L X e f

/-- A thread exits after its register request (`Safety.RegFacts.exit`). -/
@[expose] def RegExit (L : Launch) (X : Execution) : Prop :=
  ∀ {h k pc : Nat}, h < L.threads → X.get (h, k) = some ⟨pc, .exit⟩ →
    1 ≤ SetMaxNReg.ordinal X (h, k)

/-- A thread of the warp of `g` in a given lane. -/
theorem warp_mate (hpre : Pre P L mem0) {g : Nat} (hg : g < L.threads) {lane : Nat}
    (hl : lane < 32) : ∃ h, h < L.threads ∧ SameWarp L g h ∧ laneOf L h = lane := by
  have hb := hpre.block
  refine ⟨g / L.block * L.block + g % L.block / 32 * 32 + lane, ?_, ?_, ?_⟩
  all_goals simp only [Launch.threads, SameWarp, SameCta, laneOf, hb] at hg ⊢
  · omega
  · refine ⟨⟨hg, ?_, ?_⟩, ?_⟩ <;> omega
  · omega

/-- A thread whose events before `k` count a register request has a request event. -/
theorem request_of_ordinal {h k : Nat} (hk : 1 ≤ SetMaxNReg.ordinal X (h, k)) :
    ∃ j pc inc n inst, X.get (h, j) = some ⟨pc, .setMaxReg inc n inst⟩ := by
  unfold SetMaxNReg.ordinal at hk
  obtain ⟨e, he, hp⟩ := List.countP_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_of_mem_take he)
  obtain ⟨pc, kind⟩ := e
  cases kind with
  | setMaxReg inc n inst => exact ⟨j, pc, inc, n, inst, hj⟩
  | _ => simp [SetMaxNReg.isRequest] at hp

/-- **Progress at a register request.** A pending thread whose last event is a register request
that not every lane of its warp has matched steps: a lane with no request is pending and
earlier. -/
theorem reg_steps (hpre : Pre P L mem0) (hs : SafeGoal kernel asms L mem0)
    (hmatch : RegMatch L X) (hexit : RegExit L X) (hw : RegWaitFacts L X)
    (hmax : Maximal L kernel asms mem0 X)
    {g : Nat} (hp : Frame.Pending L X g) (hrel : ¬ Step.Released L X g)
    (hrw : Progress.RegWait L X g) :
    Progress.Steps (timed L) mem0 X (.thread g) := by
  obtain ⟨pc, inc, n, inst, hreq, hm⟩ := hrw
  have hX := hmax.1
  have hg := hp.1
  have hsafe := hs.2 X hX
  have hlast : X.get (g, (X.tr g).length - 1) = some ⟨pc, .setMaxReg inc n inst⟩ := hreq
  have hlen : 0 < (X.tr g).length := by
    have : (X.tr g).length - 1 < (X.tr g).length := len_of_get hlast
    omega
  have hne : X.tr g ≠ [] := List.ne_nil_of_length_pos hlen
  obtain ⟨dg, hσg, hgt⟩ := hw.after hg hlast
  rw [Nat.sub_add_cancel hlen] at hσg
  obtain ⟨lane, hl, hmiss⟩ := Step.missing_member_lane hsafe hreq hm
  obtain ⟨h, hh, hwh, hlane⟩ := warp_mate hpre hg hl
  obtain ⟨hno, -⟩ := hmiss h hh hwh hlane
  -- the lane has made no request: a request of it would match `g`'s
  have hnoreq : ∀ j pc' inc' n' inst', X.get (h, j) ≠ some ⟨pc', .setMaxReg inc' n' inst'⟩ := by
    intro j pc' inc' n' inst' hj
    exact hno j (hmatch (e := (g, _)) (f := (h, j)) hg hh hwh hreq hj)
  have hnx : ∀ j pc', X.get (h, j) ≠ some ⟨pc', .exit⟩ := by
    intro j pc' hj
    obtain ⟨j', pc'', inc', n', inst', hj'⟩ := request_of_ordinal (hexit hh hj)
    exact hnoreq j' pc'' inc' n' inst' hj'
  have hph := Progress.pending_of_noExit hX hg hne hh (Progress.cluster_of_sameWarp hwh) hnx
  refine Progress.earlier_steps hmax hrel hph ?_
  have h1 : endTime L X h ≤ Time.regT := by
    exact hw.before hh hnoreq
  rw [endTime_of hσg]
  omega

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Progress

/-! # Progress at a warp-collective `tcgen05` event

A pending thread whose last event is its `k`-th warp-collective `tcgen05` event, which some lane
of its warp has not executed (`TcWait`, DEP-TC-COLLECTIVE), steps (`tc_steps`). That lane has
made at most `k` such events. It has not exited: an exit with at most `k` of them, in the warp of
a lane at its `k`-th, is unsafe (`TcUnsafe`, ERR-ALIGNED-MISMATCH). So it is pending, and it is at
a state no later than the blocked thread's state before the event (`TcWaitFacts.lag`), which is
earlier than the blocked thread's state after it (`TcWaitFacts.after`): the lane ranks below the
blocked thread. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A thread that has made more than `k` warp-collective `tcgen05` events has a `k`-th. -/
theorem tcK_of_lt {h k : Nat} (hk : k < (X.tr h).countP isTcColl) : ∃ j, X.TcK (h, j) k := by
  obtain ⟨j, e, hj, he, hjk⟩ := NamedBar.exists_ordinal isTcColl (X.tr h) hk
  exact ⟨j, ⟨e, hj, he⟩, hjk⟩

/-- **Progress at a warp-collective `tcgen05` event.** A pending thread whose last event is a
warp-collective `tcgen05` event that some lane of its warp has not executed steps: that lane is
pending and earlier. -/
theorem tc_steps (hsound : ∀ g < L.threads, (code L g).Sound) (hs : SafeGoal kernel asms L mem0)
    (htr : Frame.Tracked (code L) X) (hw : TcWaitFacts L X) (hmax : Maximal L kernel asms mem0 X)
    {g : Nat} (hp : Frame.Pending L X g) (hrel : ¬ Step.Released L X g)
    (htw : Progress.TcWait L X g) :
    Progress.Steps (timed L) mem0 X (.thread g) := by
  obtain ⟨k, hlen, hk, hnd⟩ := htw
  have hX := hmax.1
  have hg := hp.1
  have hsafe := hs.2 X hX
  have hub := Progress.safe_noUb hsafe
  have hne : X.tr g ≠ [] := List.ne_nil_of_length_pos hlen
  obtain ⟨h, hh, hsw, hnh⟩ : ∃ h, h < L.threads ∧ SameWarp L g h ∧ ∀ j, ¬ X.TcK (h, j) k := by
    by_contra hcon
    push Not at hcon
    exact hnd fun h hh hw => hcon h hh hw
  have hle : (X.tr h).countP isTcColl ≤ k := by
    by_contra hlt
    obtain ⟨j, hj⟩ := tcK_of_lt (Nat.lt_of_not_le hlt)
    exact hnh j hj
  have hnx : ∀ j pc, X.get (h, j) ≠ some ⟨pc, .exit⟩ := by
    intro j pc hj
    have htc : ¬ AlignedMismatch L kernel X := fun h => hsafe (by simp [Unsafe, h])
    obtain ⟨ev, hev, hcoll⟩ := hk.1
    refine htc ⟨.tc, .inr ⟨(g, (X.tr g).length - 1), (h, j), ev, hsw, hev, hcoll, rfl,
      ⟨pc, hj⟩, ?_⟩⟩
    show (X.tr h).countP isTcColl ≤ ((X.tr g).take ((X.tr g).length - 1)).countP isTcColl
    rw [hk.2]
    exact hle
  have hph := Progress.pending_of_noExit hX hg hne hh (Progress.cluster_of_sameWarp hsw) hnx
  obtain ⟨ev, hev, -⟩ := hk.1
  obtain ⟨d, hd⟩ := Frame.state_of_noUb hsound hX htr hub hev
  have h1 : endTime L X h ≤ stateTime L g d := hw.lag hg hh hsw hk hd hle
  have h2 : stateTime L g d < endTime L X g :=
    Progress.threadTime_after (M := timed L) hlen hd (hw.after hg hk hd)
  exact Progress.earlier_steps hmax hrel hph (by omega)

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Progress

/-! # Progress at FA4's named barriers

Every named-barrier event of FA4 is on barrier 2, a group of the warps 0-12 with the operand 416,
or on a statistics barrier `statsId st k`, a group of the softmax warp `k + 4 st` and the
correction warp `8 + k` with the operand 64 (`StatsFacts.bar_form`, `TmemLifeFacts.bar2_warp`).
So each event's barrier has a group (`NamedBar.Shape`) whose arrivals are its warps'
(`NamedBar.Sources`), and the group's warps are those of `BarGroup` (`bar_group`). A participant
lane that has not made its event of a blocked thread's ordinal has not exited and is no later than
the thread's state before its event (`BarWaitFacts.lag_sync`, `lag_warp`), which is earlier than
the thread (`BarWaitFacts.after`). With these the library steps a blocked `bar.sync`
(`bar_steps`, through `Progress.bar_sync_steps`: barrier 2's two generations, the statistics
barriers) and an unrecorded `bar.arrive` (`arrive_steps`, through `Progress.bar_arrive_steps`: the
softmax `gen` arrivals, the softmax and correction `barEnd` arrivals). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The group of a named barrier of an event.** -/
theorem bar_group (hpre : Pre P L mem0) (hst : StatsFacts L X) (hl : TmemLifeFacts L X)
    {g i pc id : Nat} {cnt : Option Nat} {m : BarMode} (hg : g < L.threads)
    (he : X.get (g, i) = some ⟨pc, .bar id cnt m⟩) :
    ∃ p : Finset Nat, NamedBar.Shape L cnt p id ∧ NamedBar.Sources L X cnt p id ∧
      ∀ w ∈ p, BarGroup id w := by
  have hb := hpre.block
  rcases hst.bar_form hg he with ⟨rfl, rfl⟩ | ⟨rfl, hw⟩
  · refine ⟨Finset.range 13, ⟨by simp, by simp [CtaBarrier.target], fun w hw => ?_, by decide⟩,
      ?_, fun w hw => .inl ⟨rfl, Finset.mem_range.mp hw⟩⟩
    · rw [hb]
      have := Finset.mem_range.mp hw
      omega
    · rintro ⟨y, j⟩ pc' cnt' ⟨m', he'⟩ hy
      refine ⟨Finset.mem_range.mpr (hl.bar2_warp hy he'), ?_⟩
      rcases hst.bar_form hy he' with ⟨-, h⟩ | ⟨-, ⟨-, h, -⟩ | ⟨h8, -, h | h, -⟩⟩
      · exact h
      all_goals omega
  · obtain ⟨st, k, hst2, hk, hid⟩ : ∃ st k, st < 2 ∧ k < 4 ∧ id = statsId st k := by
      rcases hw with ⟨h8, rfl, -⟩ | ⟨h8, h12, rfl | rfl, -⟩
      · exact ⟨warpOf L g / 4, warpOf L g % 4, by omega, by omega, by unfold statsId; omega⟩
      · exact ⟨0, warpOf L g - 8, by omega, by omega, by unfold statsId; omega⟩
      · exact ⟨1, warpOf L g - 8, by omega, by omega, by unfold statsId; omega⟩
    subst hid
    have hcard : ({k + 4 * st, 8 + k} : Finset Nat).card = 2 := Finset.card_pair (by omega)
    refine ⟨{k + 4 * st, 8 + k}, ⟨by rw [hcard]; decide, ?_, fun w hw => ?_, ?_⟩, ?_,
      fun w hw => .inr ⟨st, k, hst2, hk, rfl, by simpa using hw⟩⟩
    · rw [hcard]
      exact NamedBar.target_some_mul (n := 2) (by decide) (by decide)
    · rw [hb]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      omega
    · unfold statsId; omega
    · rintro ⟨y, j⟩ pc' cnt' ⟨m', he'⟩ hy
      rcases hst.bar_form hy he' with ⟨h2, -⟩ | ⟨hc, hw'⟩
      · unfold statsId at h2; omega
      refine ⟨?_, hc⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      simp only [statsId, warpOf] at hw' ⊢
      rcases hw' with ⟨-, h1, -⟩ | ⟨h8, h12, h1 | h1, -⟩ <;> omega

/-- A participant warp of a group lies in `BarGroup`, for a lane of the CTA. -/
theorem barGroup_lane (hb : 0 < L.block) {p : Finset Nat} {id c y : Nat}
    (hp : ∀ w ∈ p, BarGroup id w) (hy : y < L.block) (hyp : y / 32 ∈ p) :
    BarGroup id (warpOf L (c * L.block + y)) := by
  have := (NamedBar.lane_cta (c := c) hb hy).2
  unfold warpOf
  rw [this]
  exact hp _ hyp

/-- A CTA barrier fault makes a consistent execution unsafe. -/
theorem fault_unsafe (hs : SafeGoal kernel asms L mem0) {Y : Execution}
    (hY : Consistent L kernel asms mem0 Y) : ¬ CtaBarFault L Y :=
  fun hf => hs.2 Y hY (by unfold Unsafe; simp [hf])

/-- **Progress at a blocked `bar.sync`.** -/
theorem bar_steps (hpre : Pre P L mem0)
    (hsound : ∀ g < L.threads, (code L g).Sound) (hs : SafeGoal kernel asms L mem0)
    (hst : ∀ Y, Consistent L kernel asms mem0 Y → StatsFacts L Y)
    (htl : ∀ Y, Consistent L kernel asms mem0 Y → TmemLifeFacts L Y)
    (hbw : ∀ Y, Consistent L kernel asms mem0 Y → BarWaitFacts L Y)
    (htr : Frame.Tracked (code L) X) (hmax : Maximal L kernel asms mem0 X) {g : Nat}
    (hp : Frame.Pending L X g) (hnr : ¬ Step.Released L X g) (hw : Progress.BarWait L X g) :
    Progress.Steps (timed L) mem0 X (.thread g) := by
  have hX := hmax.1
  obtain ⟨id, cnt, pc, hlen, hlast, -⟩ := hw
  have hg := hp.1
  have hb : 0 < L.block := NamedBar.block_pos_of_thread_lt hg
  obtain ⟨p, hG, hS, hpg⟩ := bar_group hpre (hst X hX) (htl X hX) hg hlast
  obtain ⟨db, hdb⟩ := Frame.state_of_noUb hsound hX htr
    (Progress.safe_noUb (hs.2 X hX)) hlast
  have hgt : stateTime L g db < endTime L X g :=
    Progress.threadTime_after (M := timed L) hlen hdb ((hbw X hX).after hg hlast hdb)
  refine Progress.bar_sync_steps asms_wfStep (fun Y hY => fault_unsafe hs hY) hmax hp hnr hlen hlast
    hG hS fun y hy hyp hle => ?_
  obtain ⟨hnx, hlt⟩ := (hbw X hX).lag_sync hg (NamedBar.cta_thread_lt (NamedBar.cta_lt hg) hy)
    (NamedBar.lane_cta hb hy).1 (barGroup_lane hb hpg hy hyp) hlast hdb hle
  exact ⟨hnx, by omega⟩

/-- **Progress at an unrecorded `bar.arrive`.** -/
theorem arrive_steps (hpre : Pre P L mem0)
    (hsound : ∀ g < L.threads, (code L g).Sound) (hs : SafeGoal kernel asms L mem0)
    (hst : ∀ Y, Consistent L kernel asms mem0 Y → StatsFacts L Y)
    (htl : ∀ Y, Consistent L kernel asms mem0 Y → TmemLifeFacts L Y)
    (hbw : ∀ Y, Consistent L kernel asms mem0 Y → BarWaitFacts L Y)
    (htr : Frame.Tracked (code L) X) (hmax : Maximal L kernel asms mem0 X) {g : Nat}
    (hp : Frame.Pending L X g) (hnr : ¬ Step.Released L X g) (hw : Progress.ArriveWait L X g) :
    Progress.Steps (timed L) mem0 X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  obtain ⟨pc, id, cnt, hlast, -⟩ := id hw
  have hlen : 0 < (X.tr g).length := by
    have := len_of_get hlast
    simp only at this
    omega
  have hb : 0 < L.block := NamedBar.block_pos_of_thread_lt hg
  obtain ⟨p, hG, hS, -⟩ := bar_group hpre (hst X hX) (htl X hX) hg hlast
  obtain ⟨db, hdb⟩ := Frame.state_of_noUb hsound hX htr
    (Progress.safe_noUb (hs.2 X hX)) hlast
  have hgt : stateTime L g db < endTime L X g :=
    Progress.threadTime_after (M := timed L) hlen hdb ((hbw X hX).after hg hlast hdb)
  refine Progress.bar_arrive_steps asms_wfStep (fault_unsafe hs hX) hmax hp hnr hw hlast hG hS
    fun y hy hyw hle => ?_
  have hyt := NamedBar.cta_thread_lt (NamedBar.cta_lt hg) hy
  obtain ⟨hdiv, hmod⟩ := NamedBar.lane_cta (c := g / L.block) hb hy
  obtain ⟨hnx, hlt⟩ := (hbw X hX).lag_warp hg hyt ⟨⟨hg, hyt, hdiv.symm⟩, by rw [hmod, hyw]⟩
    hlast hdb hle
  exact ⟨hnx, by omega⟩

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Progress

/-! # Progress at the paired Tensor Memory operations

Warp 12 of the two CTAs of a cluster makes the pair's three resource operations
(`TmemFacts.event`, `warpOps`): the allocation, the relinquishment and the deallocation,
`cta_group::2`.
An operation is covered when the two CTAs' allocators performed the two requests of its pair
and paired them (`Tmem.Pair.Covered`); a thread returns from an operation once it is performed
and, if its return waits for it, covered (`Tmem.Pair.ReturnReady`).

A covered allocation can still wait for its lane-0 address store. If the leader has issued
that event, it already publishes the result. Otherwise the leader can return from allocation by
issuing the store. For an uncovered operation, take the pair's first operation number `n` whose
operations are not all made and covered (`pair_dichotomy`, through `Tmem.Pair.PairDone`).
If every lane of the pair has made its
`n`-th operation, a step completing them is ready (`Tmem.Pair.pair_ready`), recorded by a
counted extension (`tmem_ready_steps`; recording performs no commit arrive-on, so FA4's
assumptions keep their constraints, `Assumption.WfStep.quiet`). Otherwise a lane of the pair
has made at most `n` operations; it has not exited (a lane of warp 12 exits after its three,
`TmemFacts.exit`), so it is pending, and it is no later than the blocked thread's state before
its operation (`TmemWaitFacts.lag`), which is earlier than the thread's state after it
(`TcWaitFacts.after`): the lane ranks below the blocked thread (`tmemWait_steps`). The same
dichotomy passes an open `.tmem` obligation to a pending lane (`tmem_obl_dichotomy`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Progress

open PTX PTX.Tmem.Pair Classical PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **The resource operations are warp 12's**, as `TmemAlloc.warpOps` in the protocol layer. -/
theorem warpOps (hpre : Pre P L mem0) (ht : TmemFacts L X) : TmemWarpOps L X 12 where
  launch := hpre.oneDimLaunch
  cluster := hpre.cluster
  warp_lt := by rw [hpre.block]; decide
  event hg he := by
    obtain ⟨h1, h2, h3, -⟩ := ht.event hg he
    exact ⟨h1, h2, h3⟩

/-- A safe execution has no aligned mismatch. -/
theorem safe_noAligned (hs : ¬ Unsafe L kernel asms mem0 X) : ¬ AlignedMismatch L kernel X :=
  fun h => hs (by simp [Unsafe, h])

/-- **A ready step steps**: recording a ready request or pairing is a counted extension of the
execution, which performs no commit arrive-on. -/
theorem tmem_ready_steps (hmax : Maximal L kernel asms mem0 X)
    (hR : (∃ c r, Step.EntryReady L X c r) ∨ ∃ q, Step.PairingReady L X q)
    {o : Descent.Obligation} :
    Progress.Steps (timed L) mem0 X o := by
  rcases hR with ⟨c, r, hR⟩ | ⟨q, hR⟩
  · obtain ⟨Y, hY, hle, hsize, -⟩ := Step.entry_counted hmax.1 hR
      (asms_wfInOrder _ _ hmax.1 le_recordEntry (Execution.notifiedInOrder_of_eq rfl))
    exact .inl ⟨Y, hY, hle, hsize⟩
  · obtain ⟨Y, hY, hle, hsize, -⟩ := Step.pairing_counted hmax.1 hR
      (asms_wfInOrder _ _ hmax.1 le_recordPairing (Execution.notifiedInOrder_of_eq rfl))
    exact .inl ⟨Y, hY, hle, hsize⟩

/-- The `n`-th operations of the pair of `key` are made and covered. -/
@[expose] def PairDone (L : Launch) (X : Execution) (key n : Nat) : Prop :=
  ∀ s, s < 2 → ∀ ℓ : Fin 32, ∃ j, TmemOp X (pairLane L 12 key s ℓ) n j ∧
    Covered L X (pairLane L 12 key s ℓ, j)

/-- **The dichotomy at an uncovered operation**: a ready step of its pair, or a pending lane of
warp 12 of a CTA of the pair that has made no more operations than the uncovered one's. -/
theorem pair_dichotomy (hpre : Pre P L mem0) (htm : TmemFacts L X)
    (hX : Consistent L kernel asms mem0 X) (htc : ¬ AlignedMismatch L kernel X)
    {g j pc : Nat} {grp : CtaGroup} {dst : Option Loc} {act : Tmem.Request} (hg : g < L.threads)
    (he : X.get (g, j) = some ⟨pc, .tc (.resource grp dst act)⟩) (hn : ¬ Covered L X (g, j)) :
    ((∃ c r, Step.EntryReady L X c r) ∨ ∃ q, Step.PairingReady L X q) ∨
      ∃ h, Frame.Pending L X h ∧ warpOf L h = 12 ∧ ctaOf L h / 2 = ctaOf L g / 2 ∧
        tmemOps (X.tr h) ≤ tmemOps ((X.tr g).take j) := by
  have hb := hpre.block
  have hgr := hpre.grid
  have hcl := hpre.cluster
  have hto := warpOps hpre htm
  obtain ⟨h0, -, hsh⟩ := hto.event hg he
  have hm3 := lt_of_tmemShape hsh
  have hgc : g / L.block < L.grid :=
    (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [Launch.threads] using hg)
  generalize hq : g / L.block = q at hgc
  obtain ⟨key, hkd⟩ : ∃ key, key = q - q % 2 := ⟨_, rfl⟩
  have hkey : key % 2 = 0 := by omega
  have hk : key + 1 < L.grid := by omega
  obtain ⟨s0, ℓ0, hs0, hℓ0, hg0⟩ := pairLane_of (w := 12) hkey (by rw [hq]; omega) h0
  have hop0 : TmemOp X (pairLane L 12 key s0 ℓ0) (tmemOps ((X.tr g).take j)) j := by
    rw [← hg0]
    exact ⟨⟨_, _, _, _, he⟩, rfl⟩
  have hnd : ¬ PairDone L X key (tmemOps ((X.tr g).take j)) := by
    intro hd
    obtain ⟨j', hop', hc⟩ := hd s0 hs0 ⟨ℓ0, hℓ0⟩
    have hc' : Covered L X (pairLane L 12 key s0 ℓ0, j) := by
      rw [tmemOp_unique hop' hop0] at hc
      exact hc
    rw [← hg0] at hc'
    exact hn hc'
  have hex : ∃ n, ¬ PairDone L X key n := ⟨_, hnd⟩
  obtain ⟨n, hnd', hdone⟩ : ∃ n, ¬ PairDone L X key n ∧ ∀ m < n, PairDone L X key m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.mp (Nat.find_min hex hm)⟩
  have hnm : n ≤ tmemOps ((X.tr g).take j) := by
    by_contra hlt
    exact hnd (hdone _ (by omega))
  by_cases hiss : ∀ s, s < 2 → ∀ ℓ : Fin 32, n < tmemOps (X.tr (pairLane L 12 key s ℓ))
  · left
    simp only [PairDone, not_forall, not_exists, not_and] at hnd'
    obtain ⟨s1, hs1, ℓ1, hno⟩ := hnd'
    obtain ⟨j1, hop1⟩ := tmemOp_exists (hiss s1 hs1 ℓ1)
    refine pair_ready hX hto htc (n := n) hkey hk (fun s hs ℓ => ?_)
      (fun m hm s hs ℓ j hop => ?_)
    · obtain ⟨jj, hopj⟩ := tmemOp_exists (hiss s hs ℓ)
      exact ⟨jj, hopj, fun hc => hno j1 hop1
        (covered_all hX hto hkey hs ℓ.isLt hs1 ℓ1.isLt hopj hc hop1)⟩
    · obtain ⟨j', hop', hc⟩ := hdone m hm s hs ℓ
      rwa [tmemOp_unique hop hop']
  · right
    push Not at hiss
    obtain ⟨s, hs, ℓ, hle⟩ := hiss
    have hℓ := ℓ.isLt
    have hdm := pairLane_div_mod hto (key := key) (s := s) ℓ.isLt
    have hlt := pairLane_lt hto hk hs ℓ.isLt
    have hne : X.tr g ≠ [] := by
      intro h0'
      have := len_of_get he
      rw [h0'] at this
      simp at this
    refine ⟨_, Progress.pending_of_noExit hX hg hne hlt ?_ ?_, ?_, ?_, by omega⟩
    · rw [hdm.1]
      simp only [Launch.oneDim_clusterOfCta hpre.oneDimLaunch.1, hcl]
      rw [hq]
      omega
    · intro jx pc' hx
      have h3 := htm.exit hlt (by simp only [warpOf]; rw [hdm.2]; omega) hx
      have h4 : tmemOps ((X.tr (pairLane L 12 key s ℓ)).take jx) ≤
          tmemOps (X.tr (pairLane L 12 key s ℓ)) :=
        (List.take_sublist _ _).countP_le
      omega
    · simp only [warpOf]
      rw [hdm.2]
      omega
    · simp only [ctaOf]
      rw [hdm.1, hq]
      omega

/-- **An open obligation of the pair**: an uncovered operation has a ready step, or a pending
lane of warp 12 of its pair. -/
theorem tmem_obl_dichotomy (hpre : Pre P L mem0) (htm : TmemFacts L X)
    (hX : Consistent L kernel asms mem0 X) (htc : ¬ AlignedMismatch L kernel X)
    (ho : Descent.Obl L X .tmem) :
    ((∃ c r, Step.EntryReady L X c r) ∨ ∃ q, Step.PairingReady L X q) ∨
      ∃ h, Frame.Pending L X h ∧ warpOf L h = 12 := by
  simp only [Descent.Obl, Drained, not_forall] at ho
  obtain ⟨i, pc, group, dst, action, hget, hn⟩ := ho
  rcases pair_dichotomy hpre htm hX htc (Frame.lt_of_get hX hget) hget hn with
    hR | ⟨h, hp, hw, -⟩
  · exact .inl hR
  · exact .inr ⟨h, hp, hw⟩

/-- A covered allocation already has a result store, or its released leader can issue one. -/
private theorem publication_steps (hsound : ∀ g < L.threads, (code L g).Sound)
    (htr : Frame.Tracked (code L) X)
    (htm : TmemFacts L X) (hNext : NextCtx L mem0 X) {i : EvId}
    {site n : Nat} {group : CtaGroup} {dst : Option Loc}
    (he : X.get i = some ⟨site, .tc (.resource group dst (.alloc n))⟩)
    (hc : Covered L X i) (hMissing : ¬ ∃ store out, AllocResult L X store i out)
    {o : Descent.Obligation} :
    Progress.Steps (timed L) mem0 X o := by
  have hX := hNext.max.1
  obtain ⟨ws, hws, w, hw, lane, rfl⟩ := hc
  obtain ⟨grp, hv⟩ := hws.valid hX.tmemPair hw
  have hreq := (hv.2.2.1 lane).symm.trans he
  simp only [Option.some.injEq, Event.mk.injEq, Kind.tc.injEq, TcKind.resource.injEq] at hreq
  have halloc := hreq.2.2.2
  let leader := w.event L 0
  have hLead := hv.2.2.1 0
  have hprop := WarpRequest.event_props hv 0
  have hbound : leader.1 < L.threads := hprop.2.2
  have hzero : laneOf L leader.1 = 0 := by
    have hlt : w.warp * 32 < L.block := by have := hv.2.1; omega
    simp only [leader, laneOf, WarpRequest.event, Fin.val_zero, Nat.add_zero]
    rw [Nat.mul_comm w.cta, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    simp
  have hLead' : X.get leader = some ⟨w.pc, .tc (.resource grp w.dst (.alloc n))⟩ := by
    simpa only [halloc] using hLead
  obtain ⟨-, -, -, hdst⟩ := htm.event hbound hLead'
  have hdst := hdst n rfl
  have hindex : leader.2 < (X.tr leader.1).length := len_of_get hLead'
  by_cases hLater : leader.2 + 1 < (X.tr leader.1).length
  · have hEvt : X.get (leader.1, leader.2 + 1) =
        some ((X.tr leader.1)[leader.2 + 1]'hLater) :=
      List.getElem?_eq_some_iff.mpr ⟨hLater, rfl⟩
    obtain ⟨bytes, hStore⟩ := hNext.facts.alloc_result_event hNext.noUb hLead' hEvt hzero
    exact (hMissing ⟨_, baseLoc L (ctaOf L leader.1),
      AllocResult.of_warpRequest hv halloc hdst rfl hprop.1 hStore lane⟩).elim
  · have hlast : (X.tr leader.1).length - 1 = leader.2 := by omega
    have hLeadLast :
        X.get (leader.1, (X.tr leader.1).length - 1) =
          some ⟨w.pc, .tc (.resource grp w.dst (.alloc n))⟩ := by
      rw [hlast]
      exact hLead'
    have hCover : Covered L X leader := ⟨ws, hws, w, hw, 0, rfl⟩
    have hReady := ReturnReady.ready hX.tmemPair hLead'
      ⟨hCover.performed hX.tmemPair, fun _ => hCover⟩
      (fun _ _ hl => (hl hzero).elim)
    have hRel : Step.Released L X leader.1 := ⟨fun _ _ _ _ => by
      rw [hlast]
      exact hReady⟩
    have hp : Frame.Pending L X leader.1 := by
      refine ⟨hbound, Progress.not_canceled_of_peer hX hbound ?_ rfl, fun _ hExit => ?_⟩
      · intro hnil
        simp [hnil] at hindex
      · have := (Progress.exit_get hExit).symm.trans hLeadLast
        cases this
    cases hσ : Frame.stateAt (code L) X leader.1 (X.tr leader.1).length with
    | none => exact Descent.dead_steps_q asms_wfStep.wfQuiet hNext.max hNext.noUb hsound hp hσ hRel
    | some σ =>
      cases σ with
      | none => exact (htr _ _ hbound hσ).elim
      | some d =>
        rcases hNext.facts.alloc_next hbound hLeadLast hσ with hk | hn
        · exact allocStore_next_steps hNext hp hσ hk hRel
        · exact (hn hzero).elim

/-- **Progress at a paired Tensor Memory operation.** A pending thread whose last event is a
paired operation that cannot return steps by publishing its allocation result or recording a ready
step of its pair. Otherwise a lane of the pair has made no more operations, is pending and ranks
earlier. -/
theorem tmemWait_steps (hpre : Pre P L mem0)
    (hsound : ∀ g < L.threads, (code L g).Sound)
    (htr : Frame.Tracked (code L) X) (htm : TmemFacts L X) (hw : TmemWaitFacts L X)
    (htc : TcWaitFacts L X) (hNext : NextCtx L mem0 X) {g : Nat}
    (hp : Frame.Pending L X g) (hrel : ¬ Step.Released L X g) (htw : Progress.TmemWait L X g) :
    Progress.Steps (timed L) mem0 X (.thread g) := by
  have hmax := hNext.max
  have hX := hmax.1
  have hsafe := hNext.safe
  have hub := hNext.noUb
  obtain ⟨pc, group, dst, action, hlast, hnr⟩ := htw
  by_cases hnc : Covered L X (g, (X.tr g).length - 1)
  · have hm : ∃ n, action = .alloc n ∧
        ¬ ∃ store out, AllocResult L X store (g, (X.tr g).length - 1) out := by
      by_contra hn
      apply hnr
      refine ReturnReady.ready hX.tmemPair hlast ⟨hnc.performed hX.tmemPair, fun _ => hnc⟩ ?_
      intro n hnAlloc _
      by_contra hMissing
      exact hn ⟨n, hnAlloc, hMissing⟩
    obtain ⟨n, rfl, hMissing⟩ := hm
    exact publication_steps hsound htr htm hNext hlast hnc hMissing
  have hg := hp.1
  rcases pair_dichotomy hpre htm hX (safe_noAligned hsafe) hg hlast hnc with
    hR | ⟨h, hph, hh12, hhc, hle⟩
  · exact tmem_ready_steps hmax hR
  · have hlen : 0 < (X.tr g).length := by
      have : (X.tr g).length - 1 < (X.tr g).length := len_of_get hlast
      omega
    obtain ⟨d, hd⟩ := Frame.state_of_noUb hsound hX htr hub hlast
    have h1 : endTime L X h ≤ stateTime L g d :=
      hw.lag hg hph.1 hh12 hhc ⟨_, _, _, _, hlast⟩ rfl hd hle
    have h2 : stateTime L g d < endTime L X g :=
      Progress.threadTime_after (M := timed L) hlen hd (htc.after hg ⟨⟨_, hlast, rfl⟩, rfl⟩ hd)
    exact Progress.earlier_steps hmax hrel hph (by omega)

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Progress

/-! # Progress at the collective waits

A pending thread whose last event blocks (`Step.Released` fails) has one blocking part
(`Progress.thread_cases`). Each steps by its class, from the facts of `WaitInputs`:

* an unrecorded cluster-barrier operation (`Progress.clusterWait_steps`, at the cluster start
  barrier);
* a register request not every lane of its warp has matched (`reg_steps`);
* a paired Tensor Memory operation that cannot return (`tmemWait_steps`);
* a named-barrier `bar.sync` whose generation is not done (`bar_steps`);
* a warp-collective `tcgen05` event some lane of its warp has not reached (`tc_steps`);
* a `bar.arrive` without its record (`arrive_steps`);
* a bulk-group wait that is not ready (`bulkWait_steps`): an issued tensor store is not done, and
  the store obligation ranks below the thread (`Progress.rank_store_lt`).

`WaitInputs` holds the facts of one consistent execution these classes use: the thread layer's
interface structures (`ClusterFacts`, `TmemFacts`, `StatsFacts`, `TmemLifeFacts`,
`ProgressWaitFacts`) and the register
premises in the model's terms (`RegMatch`, `RegExit`, from the safety layer's
`Safety.RegFacts`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The facts of one consistent execution that the collective waits use. -/
structure WaitInputs (L : Launch) (X : Execution) : Prop where
  cluster : ClusterFacts L X
  tmem : TmemFacts L X
  stats : StatsFacts L X
  tmemLife : TmemLifeFacts L X
  /-- Two register requests of lanes of one warp match (`Safety.RegFacts.request`). -/
  regMatch : RegMatch L X
  /-- A thread exits after its register request (`Safety.RegFacts.exit`). -/
  regExit : RegExit L X
  waits : ProgressWaitFacts L X
  /-- FA4 issues no `cp.async.wait_group`. -/
  no_asyncWait : ∀ {i : EvId} {pc n : Nat}, X.get i ≠ some ⟨pc, .asyncWait n⟩

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **Progress at a bulk-group wait that is not ready.** FA4 issues no linear copy, so an issued
tensor store is not fully done: the store obligation is open and ranks below the thread. -/
theorem bulkWait_steps (hmax : Maximal L kernel asms mem0 X) (htm : TmemFacts L X) {g : Nat}
    (hrel : ¬ Step.Released L X g) (hw : Progress.BulkWait L X g) :
    Progress.Steps (timed L) mem0 X (.thread g) := by
  obtain ⟨pc, mode, n, hq, hr⟩ := hw
  refine .inr ⟨X, .store, hmax, fun hd => hr ?_, Progress.rank_store_lt hrel⟩
  exact Step.BulkWait.ready_of_drained hmax.1 hq hd fun i s ⟨pci, hi⟩ _ =>
    (htm.no_bulk hi).elim

/-- **A pending thread whose last event blocks steps**, by the class of its blocking part. -/
theorem blocked_steps (hpre : Pre P L mem0)
    (hsound : ∀ g < L.threads, (code L g).Sound) (hs : SafeGoal kernel asms L mem0)
    (htr : ∀ Y, Consistent L kernel asms mem0 Y → Frame.Tracked (code L) Y)
    (hW : ∀ Y, Consistent L kernel asms mem0 Y → WaitInputs L Y)
    (hNext : NextCtx L mem0 X) {g : Nat} (hp : Frame.Pending L X g)
    (hrel : ¬ Step.Released L X g) :
    Progress.Steps (timed L) mem0 X (.thread g) := by
  have hmax := hNext.max
  have hX := hmax.1
  have hI := hW X hX
  have hst := fun Y hY => (hW Y hY).stats
  have htl := fun Y hY => (hW Y hY).tmemLife
  have hbw := fun Y hY => (hW Y hY).waits.bar
  rcases Progress.thread_cases hX hp.1 (fun _ _ => hI.no_asyncWait) hrel with
    hw | hw | hw | hw | hw | hw | hw
  · exact Progress.clusterWait_steps asms_wfInOrder hI.cluster.toStart hI.waits.cluster.toTimes hmax
      hp hrel hw
  · exact reg_steps hpre hs hI.regMatch hI.regExit hI.waits.reg hmax hp hrel hw
  · exact tmemWait_steps hpre hsound (htr X hX) hI.tmem hI.waits.tmem hI.waits.tc hNext hp hrel hw
  · exact bar_steps hpre hsound hs hst htl hbw (htr X hX) hmax hp hrel hw
  · exact tc_steps hsound hs (htr X hX) hI.waits.tc hmax hp hrel hw
  · exact arrive_steps hpre hsound hs hst htl hbw (htr X hX) hmax hp hrel hw
  · exact bulkWait_steps hmax hI.tmem hrel hw

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Progress

/-! # The asynchronous obligations of a maximal execution

An open asynchronous obligation of a maximal execution steps. Every extension below performs no
commit arrive-on, so FA4's assumptions keep their constraints (`asms_wfInOrder`,
`Assumption.WfStep.quiet`), and the drain lemmas of the in-order library apply.

* **Bulk copies.** The kernel issues none (`TmemFacts.no_bulk`, `bulk_steps`).
* **Tensor loads.** A load whose global bytes are fixed (`TensorSources`: each has its launch
  content and no write covers it) is completed by a maximal execution
  (`Maximal.tensor_all_notified_inOrder`, `tensor_steps`).
* **Tensor stores.** A store whose staging bytes have visible source writes (`StoreSources`) is
  completed once synchronization is guarded (`Step.StoreDone.pending_issue_visible_inOrder`,
  `store_steps`). Synchronization is guarded in a safe execution whose polls spin and whose writes
  do not release (`syncGuarded`): a fault of an mbarrier record is unsafe.
* **MMAs.** An MMA whose shared operand bytes have ordered source writes (`OperandSourcesT`),
  that reads no Tensor Memory A cell its accumulator's MMAs write (`TcMma.ATmemApart`), and whose
  output layout is injective (`TcMma.LayoutInjective`) is completed by a maximal execution once
  synchronization is guarded (`Maximal.mma_all_done_tmemA`, `mma_steps`).
* **The paired Tensor Memory requests.** An uncovered operation has a ready step, recorded by a
  counted extension, or a pending lane of warp 12, which ranks below the obligation
  (`tmem_obl_dichotomy`, `tmem_steps`).

The sources of the loads, stores and MMAs are protocol facts (`AsyncSources`), supplied at the top
of the proof tree. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Progress

open PTX PTX.Proof PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- Every tensor store is valid, reads no old destination bytes, and each byte it reads has a
visible source write whose byte is defined. -/
@[expose] def StoreSources (L : Launch) (X : Execution) : Prop :=
  ∀ i a s, X.TensorStoreIssue i a s → TensorStore.Valid (i.1 / L.block) s ∧ s.reduce = none ∧
    Step.StoreDone.VisibleReadSources L X i s

/-- **The sources of the asynchronous operations**, for every maximal execution: the protocols'
facts that fix the inputs of the tensor loads and stores. -/
structure AsyncSources (L : Launch) (mem0 : Mem0) : Prop where
  /-- The tensor loads' global bytes are fixed. -/
  tensor : ∀ X, Maximal L kernel asms mem0 X → TensorSources L mem0 X
  /-- The tensor stores' staging bytes have visible sources. -/
  store : ∀ X, Maximal L kernel asms mem0 X → StoreSources L X
  /-- The MMAs' shared operand bytes have ordered sources, no MMA reads a Tensor Memory A cell
  its accumulator's MMAs write, and the output layouts are injective. -/
  mma : ∀ X, Maximal L kernel asms mem0 X →
    OperandSourcesT L X ∧ TcMma.ATmemApart X ∧ TcMma.LayoutInjective X

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- FA4's code has no thread fence (`fence.sc`, `fence.acq_rel`). -/
theorem kernel_noThreadFence : kernel.code.all (fun ins => !threadFenceOp ins.op) = true := by
  decide +kernel

/-- **FA4 makes no thread fence.** -/
theorem no_threadFence (hX : Consistent L kernel asms mem0 X) (e : EvId) (sem : FenceSem)
    (s : MbarScope) : ¬ X.ThreadFence e sem s := fun ⟨_, he⟩ =>
  no_kind_of_code hX threadFenceOp (fun k => ∃ sem s, k = .fence sem s)
    (fun _ ⟨_, _, h⟩ => by cases h) (fun hf ⟨_, _, hk⟩ => PCC.fires_threadFence_op hf hk)
    kernel_noThreadFence he ⟨_, _, rfl⟩

/-- **Synchronization is guarded** when the successful polls spin, the writes and atomics do not
release and no mbarrier record faults: FA4 makes no thread fence. -/
theorem syncGuarded_of (hX : Consistent L kernel asms mem0 X) (hr : RingFacts L X)
    (hnr : ∀ e pc a bs, X.get e = some ⟨pc, .wr a bs⟩ → a.release = false) (htm : TmemFacts L X)
    (hnf : ∀ m r, r ∈ X.objects m → r.fault = none) : SyncGuarded L kernel X where
  spin _ _ _ _ _ _ he := hr.spins (Frame.lt_of_get hX he) he
  noMemSync e f := ⟨noSynchronizesWith_of hnr (fun _ _ _ _ _ he => (htm.no_rmw he).elim) e f,
    not_fenceSync_of_noFence (no_threadFence hX) e f⟩
  noFault m _ _ r _ hr' _ _ _ := hnf m r (List.mem_of_getElem? hr')

/-- **Synchronization is guarded** in a safe execution: a faulting mbarrier record is unsafe. -/
theorem syncGuarded (hX : Consistent L kernel asms mem0 X) (hs : ¬ Unsafe L kernel asms mem0 X)
    (hr : RingFacts L X) (hp : ProgressAsyncFacts L X) (htm : TmemFacts L X) :
    SyncGuarded L kernel X :=
  syncGuarded_of hX hr (fun _ _ _ _ he => hp.no_release he) htm fun m r hrm => by
    cases hf : r.fault with
    | none => rfl
    | some f =>
      refine absurd ?_ hs
      exact .inr (.inr (.inr (.inr (.inr (.inl (.inl ⟨m, r, hrm, by simp [hf]⟩))))))

/-- The kernel issues no bulk copy, so no bulk obligation is open. -/
theorem bulk_steps (htm : TmemFacts L X) (ho : Descent.Obl L X .bulk) :
    Progress.Steps (timed L) mem0 X .bulk :=
  (ho fun _ _ ⟨_, he⟩ => (htm.no_bulk he).elim).elim

/-- The kernel issues no `cp.async.mbarrier.arrive`, so no arrive-on obligation is open. -/
theorem arriveOn_steps (htm : TmemFacts L X) (ho : Descent.Obl L X .arriveOn) :
    Progress.Steps (timed L) mem0 X .arriveOn :=
  (ho fun _ _ _ ⟨_, he⟩ => (htm.no_arriveOn he).elim).elim

/-- **A maximal execution whose tensor loads' sources are fixed has completed every load.** -/
theorem tensor_steps (hmax : Maximal L kernel asms mem0 X) (hts : TensorSources L mem0 X)
    (ho : Descent.Obl L X .tensor) :
    Progress.Steps (timed L) mem0 X .tensor :=
  (ho fun _ _ _ hi => Maximal.tensor_all_notified_inOrder asms_wfStep hmax hts hi).elim

/-- **An open store obligation steps**: an issued tensor store not fully done, whose bytes have
visible sources, extends the execution by a counted step. -/
theorem store_steps (hmax : Maximal L kernel asms mem0 X) (hsg : SyncGuarded L kernel X)
    (hss : StoreSources L X) (ho : Descent.Obl L X .store) :
    Progress.Steps (timed L) mem0 X .store := by
  obtain ⟨i, a, s, hi, hn⟩ : ∃ i a s, X.TensorStoreIssue i a s ∧
      ¬ ∃ o, X.tensorStores i = some o ∧ o.effects.fullDone = true := by
    by_contra hc
    push Not at hc
    exact ho fun i a s hi => hc i a s hi
  obtain ⟨hv, hred, hsrc⟩ := hss i a s hi
  exact .inl (Step.StoreDone.pending_issue_visible_inOrder asms_wfStep hmax.1 ⟨a, hi⟩ hv hn
    hsrc hsg hred)

/-- **A maximal execution whose MMAs' operands have sources has completed every MMA**; FA4
issues no `tcgen05.cp` or `tcgen05.shift`. -/
theorem mma_steps (hmax : Maximal L kernel asms mem0 X) (hsg : SyncGuarded L kernel X)
    (hos : OperandSourcesT L X) (hap : TcMma.ATmemApart X) (hinj : TcMma.LayoutInjective X)
    (hsc : ScoreFacts L X) (ho : Descent.Obl L X .mma) :
    Progress.Steps (timed L) mem0 X .mma := by
  refine (ho fun i hi => ?_).elim
  rcases hi with ⟨_, _, _, _, hm⟩ | ⟨c, hc⟩ | ⟨s, hs⟩
  · exact Maximal.mma_all_done_tmemA asms_wfStep hmax hsg hos hap hinj hm
  · exact (hsc.no_cp i c hc).elim
  · exact (hsc.no_shift i s hs).elim

/-- **An open obligation of the paired Tensor Memory requests steps**: a ready step is recorded
by a counted extension; otherwise a pending lane of warp 12 ranks below the obligation. -/
theorem tmem_steps (hpre : Pre P L mem0) (hs : ¬ Unsafe L kernel asms mem0 X)
    (htm : TmemFacts L X) (hmax : Maximal L kernel asms mem0 X) (ho : Descent.Obl L X .tmem) :
    Progress.Steps (timed L) mem0 X .tmem := by
  rcases tmem_obl_dichotomy hpre htm hmax.1 (safe_noAligned hs) ho with hR | ⟨h, hp, -⟩
  · exact tmem_ready_steps hmax hR
  · exact .inr ⟨X, .thread h, hmax, hp, Progress.rank_thread_lt_tmem hp.1⟩

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Progress

/-! # Progress at a warp collective

A released pending thread `g` at its `n`-th warp collective (`nextKind = .warp`) steps
(`warp_next_steps`), by the library's warp-collective steps (`Lemmas/Kernel/Progress/Warp.lean`):

* no lane of its warp has made more than `n` warp collectives (`Progress.no_ahead`: the recorded
  static parts are `WarpCollFacts.shape`'s, `warpRec`, and FA4 has no mode vote,
  `kernel_noVoteMode`);
* a lane that has made at most `n` and is not at its `n`-th is earlier (`WarpCollFacts.lag`); it
  has not exited (it would have made more, `WarpCollFacts.exit`), so it is a pending obligation
  of smaller rank;
* otherwise every lane is at its `n`-th warp collective, and every lane is released
  (`lane_released`, from `WarpCollFacts.last`). A lane whose machine reaches undefined behaviour
  performs it; else all lanes fire templates of one static part at one source position
  (`WarpCollFacts.shape`) and the warp performs one instance (`Progress.coll_batch`).

FA4 issues no cancellation request (`no_clcIssue`), so no thread is canceled and every
thread counts as launched (`no_canceled`, `launched`). -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Progress

open PTX Classical PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

theorem kernel_noVoteMode : kernel.code.all (fun ins => !Progress.voteModeOp ins.op) = true := by
  decide +kernel

/-- The recorded static parts of the warp collectives (`WarpCollFacts.shape`). -/
theorem warpRec (hw : WarpCollFacts L X) : Progress.WarpRec (code L) X (warpKey L) := by
  obtain ⟨F, hfull, hrec, -⟩ := hw.shape
  exact ⟨fun c n => (F c n).2, hfull, hrec⟩

/-- FA4 issues no cancellation request. -/
private theorem no_clcIssue (hX : Consistent L kernel asms mem0 X) {i : EvId} {pc : Nat}
    {sp : Clc.Spec} {tg : List Nat} (he : X.get i = some ⟨pc, .clcIssue sp tg⟩) : False :=
  V5.Cert.noClcIssue_of_scan hX (by decide +kernel) he

/-- No thread of a consistent execution is canceled: FA4 issues no cancellation request. -/
theorem no_canceled (hX : Consistent L kernel asms mem0 X) {h : Nat} : ¬ ClcCanceled L X h := by
  rintro ⟨-, r, hr⟩
  obtain ⟨i, s, ts, -, ⟨pc, hi⟩, -⟩ := hX.clc.canceled_has_issue hr
  exact no_clcIssue hX hi

/-- Every thread counts as launched: FA4 issues no cancellation request. -/
theorem launched (hX : Consistent L kernel asms mem0 X) (h : Nat) : Step.Launched L X h :=
  fun ⟨_, _, _, _, hi⟩ => (no_clcIssue hX hi).elim

/-- **A lane at the warp collective of a released lane is released**, both having made equally
many warp collectives. -/
theorem lane_released (hw : WarpCollFacts L X) {g h : Nat} (hg : g < L.threads)
    (hs : SameWarp L g h) {d dh : ThreadD}
    (hσ : St L X g (X.tr g).length = some (some d)) (hk : nextKind d = .warp)
    (hσh : St L X h (X.tr h).length = some (some dh)) (hkh : nextKind dh = .warp)
    (hn : (X.tr h).countP Progress.isWarpColl = (X.tr g).countP Progress.isWarpColl)
    (hrel : Step.Released L X g) : Step.Released L X h := by
  obtain ⟨R, hR⟩ := hw.last
  have hlg := hR hg hσ hk
  have hlh := hR hs.1.2.1 hσh hkh
  rw [hn, ← warpKey_eq hs] at hlh
  revert hlg hlh
  cases R (warpKey L g) ((X.tr g).countP Progress.isWarpColl) with
  | none =>
    intro _ hlh
    cases hq : X.get (h, (X.tr h).length - 1) with
    | none =>
      have h0 : X.tr h = [] := by
        by_contra hne
        have hlt : (X.tr h).length - 1 < (X.tr h).length := by
          have := List.length_pos_of_ne_nil hne
          omega
        have : X.get (h, (X.tr h).length - 1) ≠ none := by
          simp [Execution.get, List.getElem?_eq_getElem hlt]
        exact this hq
      exact Progress.released_nil h0
    | some q => exact Progress.released_of_unblocking hq (hlh q hq)
  | some r =>
    rcases r with ⟨pc, inc, n⟩ | k
    · rintro ⟨ig, hqg, hog⟩ ⟨ih, hqh, hoh⟩
      exact Progress.released_of_reg hqg hrel ⟨hs, hog.trans hoh.symm, pc, inc, n, ig, ih, hqg, hqh⟩
    · rintro ⟨hKg, -⟩ ⟨hKh, hres⟩
      exact Progress.released_of_tc hs hrel hKg hKh hres

/-- A released thread whose machine reaches undefined behaviour performs it. -/
theorem ub_ext (hX : Consistent L kernel asms mem0 X) {h : Nat} (hh : h < L.threads)
    (hrel : Step.Released L X h) {t t1 : TState} (hrun : Run kernel asms L h {} (X.tr h) (some t))
    (hl : Relation.ReflTransGen (Tau kernel asms L h) t t1) {f : Fault}
    (hout : out kernel asms L h t1 = .ev (.ub f)) :
    ∃ Y, Consistent L kernel asms mem0 Y ∧ X.le Y ∧ X.size L < Y.size L :=
  Step.plain_counted_extension hX hh (.inr (launched hX h)) hrel hrun hl (o := none)
    ⟨_, hout, rfl, rfl⟩ trivial rfl nofun nofun nofun rfl (hX.tmemPairResult.snoc_not_wr nofun)
    (snoc_wf hX)

/-- A lane of the warp of a lane at a warp collective has not exited when it has made at most
as many warp collectives. -/
theorem lane_noExit (hX : Consistent L kernel asms mem0 X)
    (hsound : ∀ g < L.threads, (code L g).Sound) (htr : Frame.Tracked (code L) X)
    (hub : ¬ HasUb X) (hw : WarpCollFacts L X) {g h : Nat} {d : ThreadD} (hg : g < L.threads)
    (hs : SameWarp L g h) (hσ : St L X g (X.tr g).length = some (some d))
    (hk : nextKind d = .warp)
    (hle : (X.tr h).countP Progress.isWarpColl ≤ (X.tr g).countP Progress.isWarpColl) :
    Frame.Pending L X h := by
  obtain ⟨T, hT1, hT2⟩ := hw.exit
  refine ⟨hs.1.2.1, no_canceled hX, fun pc hl => ?_⟩
  have hex := Progress.exit_get hl
  obtain ⟨dx, hdx⟩ := Frame.state_of_noUb hsound hX htr hub hex
  have h1 := hT1 hg hσ hk
  have h2 := hT2 hs.1.2.1 hdx hex
  have h3 := V5.Core.countP_take_mono Progress.isWarpColl (X.tr h) (Nat.sub_le (X.tr h).length 1)
  rw [List.take_length] at h3
  rw [← warpKey_eq hs] at h2
  omega

/-- **Progress at a warp collective.** -/
theorem warp_next_steps (hpre : Pre P L mem0)
    (hsound : ∀ g < L.threads, (code L g).Sound) (hs : SafeGoal kernel asms L mem0)
    (htr : Frame.Tracked (code L) X) (hnext : NextFacts L X) (hw : WarpCollFacts L X)
    (hmax : Maximal L kernel asms mem0 X) {g : Nat} (hp : Frame.Pending L X g) {d : ThreadD}
    (hσ : St L X g (X.tr g).length = some (some d)) (hk : nextKind d = .warp)
    (hrel : Step.Released L X g) :
    Progress.Steps (timed L) mem0 X (.thread g) := by
  have hX := hmax.1
  have hg := hp.1
  have hub := Progress.safe_noUb (hs.2 X hX)
  obtain ⟨tg, hrg⟩ := Frame.run_some hX hub hp
  have hle : ∀ h, SameWarp L g h →
      (X.tr h).countP Progress.isWarpColl ≤ (X.tr g).countP Progress.isWarpColl :=
    fun h hsw => Nat.le_of_not_lt fun hlt =>
      Progress.no_ahead kernel_noVoteMode warpKey_eq hX hsound htr hub (warpRec hw) hg hsw hrg hlt
  by_cases hall : ∀ h, SameWarp L g h →
      (X.tr h).countP Progress.isWarpColl = (X.tr g).countP Progress.isWarpColl ∧
      ∃ dh, St L X h (X.tr h).length = some (some dh) ∧ nextKind dh = .warp
  · -- every lane at the collective
    have hrels : ∀ h, SameWarp L g h → Step.Released L X h := fun h hsw => by
      obtain ⟨hn, dh, hσh, hkh⟩ := hall h hsw
      exact lane_released hw hg hsw hσ hk hσh hkh hn hrel
    have hfire : ∀ h, SameWarp L g h → ∃ t t1 m, Run kernel asms L h {} (X.tr h) (some t) ∧
        Relation.ReflTransGen (Tau kernel asms L h) t t1 ∧ out kernel asms L h t1 = .ev m ∧
        ((∃ f, m = .ub f) ∨
          (t1.pc =
            (Classical.choose hw.shape (warpKey L g) ((X.tr g).countP Progress.isWarpColl)).1 ∧
          Progress.tmplShape m = some
            (Classical.choose hw.shape (warpKey L g)
              ((X.tr g).countP Progress.isWarpColl)).2)) := by
      intro h hsw
      obtain ⟨hn, dh, hσh, hkh⟩ := hall h hsw
      have hh := hsw.1.2.1
      obtain ⟨t, hr⟩ := Frame.run_some hX hub (lane_noExit hX hsound htr hub hw hg hsw hσ hk
        (hle h hsw))
      obtain ⟨t1, m, hτ, hat, hout, -⟩ := hnext.fire hh hσh hr
      have hsh := (Classical.choose_spec hw.shape).2.2 hh hσh hkh hat hout
      rw [hn, ← warpKey_eq hsw] at hsh
      exact ⟨t, t1, m, hr, hτ, hout, hsh⟩
    by_cases hubl : ∃ h, SameWarp L g h ∧ ∃ t t1 f, Run kernel asms L h {} (X.tr h) (some t) ∧
        Relation.ReflTransGen (Tau kernel asms L h) t t1 ∧ out kernel asms L h t1 = .ev (.ub f)
    · obtain ⟨h, hsw, t, t1, f, hr, hτ, hout⟩ := hubl
      exact .inl (ub_ext hX hsw.1.2.1 (hrels h hsw) hr hτ hout)
    · push Not at hubl
      refine .inl (Progress.coll_batch hX (by rw [hpre.block]) hg
        (pc := (Classical.choose hw.shape (warpKey L g) ((X.tr g).countP Progress.isWarpColl)).1)
        ((Classical.choose_spec hw.shape).1 (warpKey L g) ((X.tr g).countP Progress.isWarpColl))
        (fun h hsw => ?_) (fun h _ => .inr (launched hX h))
        (fun _ _ _ => asms_wfInOrder _ _ hX le_appendLanes (Execution.notifiedInOrder_of_eq rfl))
        hrels)
      obtain ⟨t, t1, m, hr, hτ, hout, hm⟩ := hfire h hsw
      rcases hm with ⟨f, rfl⟩ | ⟨hpc, hsh⟩
      · exact (hubl h hsw t t1 f hr hτ hout).elim
      · exact ⟨t, t1, m, hr, hτ, hout, hpc, hsh⟩
  · -- a lane not at the collective is earlier
    push Not at hall
    obtain ⟨h, hsw, hnot⟩ := hall
    have hlag := hw.lag hg hsw.1.2.1 hsw hσ hk (hle h hsw) fun ⟨hn, dh, hσh, hkh⟩ =>
      hnot hn dh hσh hkh
    have hph := lane_noExit hX hsound htr hub hw hg hsw hσ hk (hle h hsw)
    have htime : endTime L X h < endTime L X g := by
      rw [endTime_of hσ]
      exact hlag.2
    refine .inr ⟨X, .thread h, hmax, hph, ?_⟩
    rw [Progress.rank_released hrel]
    exact Progress.rank_lt_of_time_lt htime

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Progress

/-! # The progress assembly (draft): every open obligation steps

Every open obligation of a maximal execution steps (`obl_steps`), so every maximal execution is
complete (`progress_of_remaining`, through `Descent.progress_of_steps` and the cover).

A pending thread splits on its last event.

* Released, without a state: the thread performs its undefined behaviour
  (`Descent.dead_steps`); a stopped machine (`some none`) is excluded by the machine's tracking
  of every thread (`htr`, `tracked` of the thread layer).
* Released, at a state: the kind of its next event (`nextKind`) picks the class. A plain
  event, a read, the exit, an mbarrier initialization or arrival, a copy or store issue, an MMA,
  a commit, a cluster barrier operation, a named-barrier arrival, a register request, a paired
  Tensor Memory operation, a Tensor Memory load or store or their waits and a bulk-group wait
  are performed (`next_steps`, from the thread layer's `NextFacts` and the facts of the whole
  execution `NextSafe`, which the root proves from the safety goal). At an mbarrier poll the
  thread is at a wait whose blockers are earlier (`polls_of`, from `PollsBlocked`, which
  `Polls/Waits.lean` proves from `Remaining.polls`, `Remaining.pollInputs` and the protocols'
  blocker exports), which steps by `Progress.mbar_at_steps`. At a warp collective the whole warp
  performs it, or a lane of the warp is earlier (`warp_next_steps`, from the thread layer's
  `WarpCollFacts`).
* Blocked (`Progress.thread_cases`): at an unrecorded cluster-barrier operation, a register
  request, a paired Tensor Memory operation, a named-barrier generation, a warp-collective
  `tcgen05` event or an unrecorded `bar.arrive`, it steps by its class (`blocked_steps`,
  `Progress/Collective.lean`), from the facts of `Remaining.waits`.

The asynchronous obligations: a commit's delivery steps (`commit_steps`); CLC requests are
always notified in a maximal execution (`clc_steps`); bulk copies are not issued
(`bulk_steps`); tensor copies and tensor stores complete once their sources are fixed
(`tensor_steps`, `store_steps`, with the protocols' `AsyncSources`); the paired Tensor Memory
requests drain or pass to a pending lane (`tmem_steps`); MMAs complete once their operands have
sources (`mma_steps`).

`Remaining` holds the facts the layer below and the classes not written yet must supply; each
field names the classes it stands for. -/

namespace PTX.Kernels.FlashAttn4Fwd.Proof.Progress

open PTX Classical PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

/-- The descent step of an obligation in a maximal execution. -/
abbrev StepsAt (L : Launch) (mem0 : Mem0) (X : Execution) (o : Descent.Obligation) : Prop :=
  Progress.Steps (timed L) mem0 X o

/-- **The remaining premises of the progress goal.** -/
structure Remaining (L : Launch) (mem0 : Mem0) : Prop where
  /-- Every commit has mask 3 over a cluster of two (`TcFacts.commit_spec`), so all commits
  target the same ranks: a commit's arrive-ons can be performed in issue order. -/
  commit_mask : ∀ X, Consistent L kernel asms mem0 X → ∀ (i : EvId) (sp : TcCommit.Spec),
    X.Commit i sp → sp.mask = 3 ∧ sp.clusterSize = 2
  /-- The thread layer's facts of a thread's next event (`next_steps`), for every consistent
  execution. -/
  next : ∀ X, Consistent L kernel asms mem0 X → NextFacts L X
  /-- The thread layer's facts at the mbarrier polls (`ProgressPolls`: per wait class, the
  waiter polls its object and a producer short of the waiter's phase lags it), for every
  consistent execution. -/
  polls : ∀ X, Consistent L kernel asms mem0 X → ProgressPolls L X
  /-- The thread layer's existing exports the poll blockers read (`PollInputs`: the routes'
  facts and the older facts), for every consistent execution of a launch satisfying the
  precondition. -/
  pollInputs : ∀ P X, Pre P L mem0 → Consistent L kernel asms mem0 X → PollInputs P L X
  /-- The thread layer's facts at the warp collectives (`WarpCollFacts`: the lanes of a warp
  agree on their warp collectives by ordinal, release before them alike, exit after all of them,
  and a lane not yet at a collective is earlier), for every consistent execution. -/
  warpColl : ∀ X, Consistent L kernel asms mem0 X → WarpCollFacts L X
  /-- The facts the collective waits use (`blocked_steps`), for every consistent execution: the
  thread layer's `ClusterFacts`, `TmemFacts`, `StatsFacts`, `TmemLifeFacts` and
  `ProgressWaitFacts`, and the register premises `RegMatch`, `RegExit` (from
  `Safety.RegFacts`, `regMatch_of`, `regExit_of`). -/
  waits : ∀ X, Consistent L kernel asms mem0 X → WaitInputs L X
  /-- The thread layer's exports the asynchronous obligations use (bulk copies, MMAs, tensor
  copies, tensor stores, the paired Tensor Memory requests), for every consistent execution of a
  launch satisfying the precondition. -/
  async : ∀ P X, Pre P L mem0 → Consistent L kernel asms mem0 X → AsyncInputs P L X

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A safe execution has no undefined behaviour. -/
theorem noUb_of_safe (hsafe : ¬ Unsafe L kernel asms mem0 X) : ¬ HasUb X :=
  fun h => hsafe (by unfold Unsafe; exact .inl h)

/-- A thread's earlier commit targets every rank a later one targets (`Remaining.commit_mask`). -/
theorem commit_prev (hR : Remaining L mem0) (hX : Consistent L kernel asms mem0 X) :
    ∀ (g j j' pc pc' : Nat) (sp sp' : TcCommit.Spec) (rank : Fin 16) (m : Loc),
      X.get (g, j) = some ⟨pc, .tc (.commit sp)⟩ → (fun _ => true : Nat → Bool) pc = true →
      X.get (g, j') = some ⟨pc', .tc (.commit sp')⟩ → j < j' →
      TcCommit.target sp' rank = some m → ∃ m', TcCommit.target sp rank = some m' := by
  intro g j j' pc pc' sp sp' rank m he _ he' _ ht
  obtain ⟨h1, h2⟩ := hR.commit_mask X hX _ sp ⟨pc, he⟩
  obtain ⟨h1', h2'⟩ := hR.commit_mask X hX _ sp' ⟨pc', he'⟩
  unfold TcCommit.target at ht ⊢
  rw [h1', h2'] at ht
  rw [h1, h2]
  split_ifs at ht with hc
  exact ⟨_, ite_eq_left_of_eq_true _ _ (eq_true hc)⟩

/-- **A commit's delivery steps**: when every MMA it tracks has started, the delivery happened
in a maximal execution, the commits of a thread delivering in issue order (as the commit-order
assumption's constraint asks); otherwise a tracked MMA is an open MMA obligation of smaller
rank. -/
theorem commit_steps (hR : Remaining L mem0) (hmax : Maximal L kernel asms mem0 X)
    (ho : Descent.Obl L X .commit) : StepsAt L mem0 X .commit := by
  by_cases hs : ∀ i, (∃ c, AsyncCopy.TracksMma X i c) → X.async.mmaStarted i = true
  · refine (ho fun i s rank m hi ht => ?_).elim
    exact Maximal.commit_notified_inOrder asms_wfStep hmax (commit_prev hR hmax.1) hi ht
      fun x hx => hs x ⟨i, hx⟩
  · push Not at hs
    obtain ⟨x, ⟨c, hx⟩, hns⟩ := hs
    obtain ⟨-, -, hta, -⟩ := hx
    refine .inr ⟨X, .mma, hmax, fun hall => ?_, by simp [Progress.rank]⟩
    have hd := hall x hta
    have := hmax.1.tma.2.1.2 x hd
    rw [this] at hns
    exact hns rfl

/-- A maximal execution has notified every target of every CLC request. -/
theorem clc_steps (hmax : Maximal L kernel asms mem0 X) (ho : Descent.Obl L X .clc) :
    StepsAt L mem0 X .clc :=
  (ho fun _ _ _ hi => Maximal.clc_notified_inOrder asms_wfStep hmax hi).elim

/-- The facts the classes of a released pending thread use, in a maximal execution. -/
theorem nextCtx (hR : Remaining L mem0) (hA : AsyncSources L mem0)
    (hN : ∀ X, Consistent L kernel asms mem0 X → NextSafe L X) (hpre : Pre P L mem0)
    (hs : SafeGoal kernel asms L mem0) (hmax : Maximal L kernel asms mem0 X) :
    NextCtx L mem0 X := by
  have hi := hR.async P X hpre hmax.1
  have hsafe := hs.2 X hmax.1
  exact ⟨hmax, hsafe, hR.next X hmax.1, hN X hmax.1,
    syncGuarded hmax.1 hsafe hi.rings hi.progress hi.tmem,
    fun _ _ _ _ he => hi.progress.no_release he,
    fun _ _ _ _ _ he => (hi.tmem.no_rmw he).elim, no_threadFence hmax.1, (hA.mma X hmax).2.2⟩

variable (hR : Remaining L mem0) (hA : AsyncSources L mem0)
    (hN : ∀ X, Consistent L kernel asms mem0 X → NextSafe L X) (hP : PollsBlocked L mem0)
    (htr : ∀ X, Consistent L kernel asms mem0 X → Frame.Tracked (code L) X) (hpre : Pre P L mem0)
    (hsound : ∀ g < L.threads, (code L g).Sound)
include hR hA hN hP htr hpre hsound

/-- **A pending thread steps.** -/
theorem thread_steps (hs : SafeGoal kernel asms L mem0) (hmax : Maximal L kernel asms mem0 X)
    {g : Nat} (hp : Frame.Pending L X g) : StepsAt L mem0 X (.thread g) := by
  have hX := hmax.1
  have hub := noUb_of_safe (hs.2 X hX)
  by_cases hrel : Step.Released L X g
  · cases hσ : Frame.stateAt (code L) X g (X.tr g).length with
    | none => exact Descent.dead_steps_q asms_wfStep.wfQuiet hmax hub hsound hp hσ hrel
    | some σ =>
      cases σ with
      | none => exact absurd hσ (htr X hX g _ hp.1)
      | some d =>
        cases hk : nextKind d with
        | wait =>
          obtain ⟨b, h, hb, h2⟩ := polls_of hP hmax hp hrel hσ hk
          have hne := ne_nil_of_kind hσ (by rw [hk]; decide)
          exact Progress.mbar_at_steps asms_wfStep hub hmax hp hrel hne h hb h2
        | warp =>
          exact warp_next_steps hpre hsound hs (htr X hX) (hR.next X hX) (hR.warpColl X hX) hmax
            hp hσ hk hrel
        | _ => exact next_steps (nextCtx hR hA hN hpre hs hmax) hp hσ hrel (by rw [hk]; exact id)
  · exact blocked_steps hpre hsound hs htr hR.waits (nextCtx hR hA hN hpre hs hmax) hp hrel

/-- **Every open obligation steps.** -/
theorem obl_steps (hs : SafeGoal kernel asms L mem0) (hmax : Maximal L kernel asms mem0 X)
    {o : Descent.Obligation} (ho : Descent.Obl L X o) : StepsAt L mem0 X o := by
  have hi := hR.async P X hpre hmax.1
  have hsafe := hs.2 X hmax.1
  cases o with
  | thread g => exact thread_steps hR hA hN hP htr hpre hsound hs hmax ho
  | bulk => exact bulk_steps hi.tmem ho
  | arriveOn => exact arriveOn_steps hi.tmem ho
  | mma =>
    obtain ⟨hos, hap, hinj⟩ := hA.mma X hmax
    exact mma_steps hmax (syncGuarded hmax.1 hsafe hi.rings hi.progress hi.tmem) hos hap hinj
      hi.score ho
  | clc => exact clc_steps hmax ho
  | tensor => exact tensor_steps hmax (hA.tensor X hmax) ho
  | store =>
    exact store_steps hmax (syncGuarded hmax.1 hsafe hi.rings hi.progress hi.tmem) (hA.store X hmax)
      ho
  | commit => exact commit_steps hR hmax ho
  | tmem => exact tmem_steps hpre hsafe hi.tmem hmax ho

/-- **Progress from the remaining premises**, given the sources of the asynchronous operations
(`AsyncSources`, from the protocols), the facts of the whole execution at a thread's next event
(`NextSafe`, from the safety goal) and the poll blockers (`PollsBlocked`, from
`Polls/Waits.lean`). -/
theorem progress_of_remaining (hs : SafeGoal kernel asms L mem0)
    : ProgressGoal kernel asms L mem0 :=
  Descent.progress_of_steps (Descent.Obl L) (Progress.rank (timed L))
    (fun _ _ hc => Descent.cover hc)
    fun _ _ hmax ho => obl_steps hR hA hN hP htr hpre hsound hs hmax ho

end

end PTX.Kernels.FlashAttn4Fwd.Proof.Progress

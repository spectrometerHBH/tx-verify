-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Support
public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Lemmas.Kernel.Obligation
public import Lemmas.V5.Kernel.Next
public import Lemmas.Hw.Step.Released
public import Lemmas.V5.Kernel.Descent
public import Lemmas.Hw.Step.Drain
public import Lemmas.Hw.Step.MmaDrain
public import Lemmas.Hw.Step.TensorDrain
public import Lemmas.Hw.Step.Cluster
public import Lemmas.Hw.Step.Issue
public import Lemmas.Protocol.ClusterLaneCount
public import Lemmas.Hw.Step.ClusterReady
import Kernels.Fp16Gemm8192.Proof.SafeFacts

public section

section
/-! # The progress descent: ranks and the step for each obligation

A pending thread is ranked by the time of its next event in the sequential schedule of the rank
table (`ThreadD.vtime`), plus one while its last event still blocks (`Step.Released` fails).
The table's times are even, so a thread that must perform an event before another thread's
next event ranks below that thread whether or not either is blocked, and recording a pending
collective lowers the rank of the thread that issued it. A thread in
the exit stage ranks above every thread outside it (`exitBase`), so a thread waiting at the exit
barrier ranks above every thread that has not arrived. An asynchronous copy, MMA or request
ranks 1 and a commit's delivery 2, above the MMAs it waits for; a paired Tensor Memory or
register request ranks above every thread, whose collective requests it waits for.

Every open obligation of a maximal execution either extends it by a counted event or passes to
an open obligation of smaller rank in a maximal execution (`V5.Descent.Steps` with `Descent.Obl` and
`rank`). Then every maximal execution is complete (`V5.Descent.progress_of_steps`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 Classical

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

/-- The kernel's assumptions hold of every execution. -/
theorem prod_wf {L : Launch} {mem0 : Mem0} (Y : Execution) : ∀ a ∈ Prod, a.wf L mem0 Y := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> trivial

/-- The kernel's assumptions put no well-formedness constraint on executions. -/
theorem prod_wfFree {L : Launch} {mem0 : Mem0} : Assumption.WfFree L mem0 Prod :=
  fun a ha Y => prod_wf Y a ha

/-- The time of thread `h`'s next event if it is outside the exit stage, else 0. -/
@[expose] def baseTime (L : Launch) (X : Execution) (h : Nat) : Nat :=
  match V5.Frame.stateAt (code L) X h (X.tr h).length with
  | some (some d) => if d.exitOff.isSome then 0 else d.vtime L h (X.tr h)
  | _ => 0

/-- A time above every thread's next event outside the exit stage. -/
@[expose] def exitBase (L : Launch) (X : Execution) : Nat :=
  1 + ∑ h ∈ Finset.range L.threads, baseTime L X h

/-- The time of thread `g`'s next event: the rank table outside the exit stage, above
`exitBase` inside it. -/
@[expose] def threadTime (L : Launch) (X : Execution) (g : Nat) : Nat :=
  match V5.Frame.stateAt (code L) X g (X.tr g).length with
  | some (some d) =>
    match d.exitOff with
    | some o => exitBase L X + o
    | none => d.vtime L g (X.tr g)
  | _ => 0

/-- The rank of an obligation. -/
@[expose] def rank (L : Launch) (X : Execution) : Descent.Obligation → Nat
  | .thread g => threadTime L X g + (if Step.Released L X g then 0 else 1)
  | .commit => 2
  | .tmem => exitBase L X + 20
  | _ => 1

/-- A thread ranks at most one above its time. -/
theorem rank_thread_le {L : Launch} {X : Execution} {g : Nat} :
    rank L X (.thread g) ≤ threadTime L X g + 1 := by
  simp only [rank]
  split <;> omega

/-- A thread whose last event is released ranks at its time. -/
theorem rank_released {L : Launch} {X : Execution} {g : Nat} (h : Step.Released L X g) :
    rank L X (.thread g) = threadTime L X g := by
  simp [rank, h]

/-- A thread outside the exit stage has the rank table's time. -/
theorem threadTime_of {L : Launch} {X : Execution} {g : Nat} {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (he : d.exitOff = none) :
    threadTime L X g = d.vtime L g (X.tr g) := by
  simp [threadTime, hσ, he]

/-- A thread in the exit stage has a time above every thread's outside it. -/
theorem baseTime_lt_exitBase {L : Launch} {X : Execution} {h : Nat} (hh : h < L.threads) :
    baseTime L X h < exitBase L X := by
  have := Finset.single_le_sum (f := baseTime L X) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hh)
  simp only [exitBase]
  omega

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # Asynchronous obligations of a maximal execution

The kernel's assumptions constrain no execution (`prod_wfFree`), so every asynchronous stage
the model allows to complete has completed in a maximal execution (`Lemmas/Hw/Step/Drain`). A
maximal execution has no open CLC obligation (`clc_steps`), and no open MMA obligation when the
MMAs' operands have sources (`mma_steps`, `OperandSources`, which the input ring proves), and no
open tensor-load obligation when the loads' global sources are fixed (`tensor_steps`,
`TensorSources`). The kernel's code has no `tcgen05.cp`, `tcgen05.shift` and
`cp.async.mbarrier.arrive` (decided on the code), so no Tensor Core copy or shift and no arrive-on
is ever open (`no_cp`, `no_shift`, `arriveOn_steps`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {L : Launch} {mem0 : Mem0} {X : Execution}

/-- A maximal execution has notified every target of every cancellation request. -/
theorem clc_steps (hmax : Maximal L kernel Prod mem0 X) (ho : Descent.Obl L X .clc) :
    V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L) (rank L) X .clc :=
  (ho fun _ _ _ hi => Maximal.clc_notified prod_wfFree hmax hi).elim

/-- No event of a consistent execution is a `cp.async` group wait. -/
theorem no_asyncWait (hX : Consistent L kernel Prod mem0 X) {i : EvId} {pc n : Nat} :
    X.get i ≠ some ⟨pc, .asyncWait n⟩ :=
  fun he => not_event_of_code hX (bad := fun c => c == .asyncWait)
    (pred := fun k => ∃ n, k = .asyncWait n) (by decide +kernel) (fun _ ⟨_, h⟩ => by cases h)
    (fun c k hc ⟨_, hk⟩ => by rw [hk] at hc; cases c <;> simp [EventInClass] at hc ⊢) he ⟨n, rfl⟩

/-- No event of a consistent execution is a Tensor Core copy. -/
theorem no_cp (hX : Consistent L kernel Prod mem0 X) : ∀ e c, ¬ X.CpIssue e c :=
  fun _ c ⟨_, he⟩ => not_event_of_code hX (bad := isTcCpClass)
    (pred := fun k => ∃ c, k = .tc (.cp c)) (by decide +kernel) (fun _ ⟨_, h⟩ => by cases h)
    (fun c k hc ⟨_, hk⟩ => by rw [hk] at hc; cases c <;> simp [EventInClass, isTcCpClass] at hc ⊢)
    he ⟨c, rfl⟩

/-- No event of a consistent execution is a Tensor Core shift. -/
theorem no_shift (hX : Consistent L kernel Prod mem0 X) : ∀ e s, ¬ X.ShiftIssue e s :=
  fun _ s ⟨_, he⟩ => not_event_of_code hX (bad := fun c => c == .tcShift)
    (pred := fun k => ∃ s, k = .tc (.shift s)) (by decide +kernel) (fun _ ⟨_, h⟩ => by cases h)
    (fun c k hc ⟨_, hk⟩ => by rw [hk] at hc; cases c <;> simp [EventInClass] at hc ⊢) he ⟨s, rfl⟩

/-- No event of a consistent execution is a `cp.async.mbarrier.arrive`. -/
theorem no_asyncArrive (hX : Consistent L kernel Prod mem0 X) :
    ∀ e m noinc, ¬ X.AsyncArrive e m noinc :=
  fun _ m noinc ⟨_, he⟩ => not_event_of_code hX (bad := fun c => c == .asyncArrive)
    (pred := fun k => ∃ m noinc, k = .asyncArrive m noinc) (by decide +kernel)
    (fun _ ⟨_, _, h⟩ => by cases h)
    (fun c k hc ⟨_, _, hk⟩ => by rw [hk] at hc; cases c <;> simp [EventInClass] at hc ⊢)
    he ⟨m, noinc, rfl⟩

/-- A maximal execution whose MMAs' operands have sources has completed every MMA; the kernel
issues no other Tensor Core operation that a commit tracks. -/
theorem mma_steps (hmax : Maximal L kernel Prod mem0 X) (hsg : SyncGuarded L kernel X)
    (hos : OperandSources L X 8192 8192)
      (ho : Descent.Obl L X .mma) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X .mma := by
  refine (ho fun i hi => ?_).elim
  rcases hi with ⟨_, _, _, _, hi⟩ | ⟨c, hc⟩ | ⟨sh, hsh⟩
  · exact Maximal.mma_all_done prod_wfFree hmax hsg hos hi
  · exact (no_cp hmax.1 i c hc).elim
  · exact (no_shift hmax.1 i sh hsh).elim

/-- The kernel issues no `cp.async.mbarrier.arrive`, so no arrive-on obligation is open. -/
theorem arriveOn_steps (hmax : Maximal L kernel Prod mem0 X) (ho : Descent.Obl L X .arriveOn) :
    V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L) (rank L) X .arriveOn :=
  (ho fun i m noinc ha => (no_asyncArrive hmax.1 i m noinc ha).elim).elim

/-- A maximal execution whose tensor loads' sources are fixed has completed every tensor load. -/
theorem tensor_steps (hmax : Maximal L kernel Prod mem0 X) (hts : TensorSources L mem0 X)
    (ho : Descent.Obl L X .tensor) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X .tensor :=
  (ho fun _ _ _ hi => Maximal.tensor_all_notified prod_wfFree hmax hts hi).elim

/-- The kernel issues no linear copy, so a safe maximal execution has no open copy obligation. -/
theorem bulk_steps (hmax : Maximal L kernel Prod mem0 X) (ht : ThreadFacts L X) (hub : ¬ HasUb X)
    (ho : Descent.Obl L X .bulk) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X .bulk := by
  refine (ho fun i s hb => ?_).elim
  obtain ⟨pc, he⟩ := hb
  have hg : i.1 < L.threads := V5.Frame.lt_of_get hmax.1 he
  obtain ⟨d, hσ⟩ := V5.Frame.state_of_noUb ht.sound hmax.1 ht.tracked hub he
  exact ((ht.ring_event hg he hσ).copy s rfl).elim

/-- A commit's delivery steps: when every MMA it tracks has started the delivery happened in a
maximal execution, otherwise a tracked MMA is an open MMA obligation of smaller rank. The
kernel issues no Tensor Core copy or shift. -/
theorem commit_steps (hmax : Maximal L kernel Prod mem0 X) (ho : Descent.Obl L X .commit) :
    V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L) (rank L) X .commit := by
  classical
  by_cases hs : ∀ i, (∃ c, AsyncCopy.TracksMma X i c) → X.async.mmaStarted i = true
  · refine (ho fun i s rank m hi ht => ?_).elim
    exact Maximal.commit_notified_of_started prod_wfFree hmax hi ht fun x hx => hs x ⟨i, hx⟩
  · push Not at hs
    obtain ⟨x, ⟨c, hx⟩, hns⟩ := hs
    obtain ⟨-, -, hta, -⟩ := hx
    refine .inr ⟨X, .mma, hmax, fun hall => ?_, by simp [rank]⟩
    have hd := hall x hta
    have := hmax.1.tma.2.1.2 x hd
    rw [this] at hns
    exact hns rfl

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # The cluster stages of the rank table

Every thread makes the same four cluster barrier operations: the prologue's arrival and wait, then
the exit's (`ThreadD.clOps`, `clEvent`). A thread that has made fewer of them than another, which
has made at least one, is earlier in the rank table (`time_lt_of_clOps`): the prologue's operations
are at times 50 and 52, every later prologue or role site outside the exit stage is at time 54 or
later, and the exit's operations are at offsets 0 and 2 of the exit stage, which is above every
thread outside it. A thread of a started cluster is not canceled (`not_canceled_of_peer`). -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {L : Launch} {X : Execution}

/-- The time bounds of a state by its cluster operations. -/
theorem clOps_stage (d : ThreadD) (L : Launch) (g : Nat) (es : List Event) :
    (d.clOps = 0 → d.exitOff = none ∧ d.vtime L g es ≤ 50) ∧
    (d.clOps = 1 → d.exitOff = none ∧ d.vtime L g es = 52) ∧
    (d.clOps = 2 → (d.exitOff = none ∧ 54 ≤ d.vtime L g es) ∨ d.exitOff = some 0) ∧
    (d.clOps = 3 → d.exitOff = some 2) ∧
    (4 ≤ d.clOps → ∃ o, d.exitOff = some o ∧ 4 ≤ o) ∧ d.clOps ≤ 4 := by
  rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
      ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
  · cases site
    case init i =>
      simp [ThreadD.clOps, ThreadD.exitOff, ThreadD.vtime, Prologue.Site.vtime]
      omega
    all_goals simp [ThreadD.clOps, ThreadD.exitOff, ThreadD.vtime, Prologue.Site.vtime]
  · cases site <;> simp [ThreadD.clOps, ThreadD.exitOff, ThreadD.vtime, Loader.vtime,
      Loader.exitOff, ringAt, blockAt] <;> omega
  · cases site <;> simp [ThreadD.clOps, ThreadD.exitOff, ThreadD.vtime, Mma.vtime, Mma.exitOff,
      ringAt, blockAt] <;> omega
  · cases site <;> simp [ThreadD.clOps, ThreadD.exitOff, ThreadD.vtime, Scheduler.vtime,
      Scheduler.exitOff, blockAt] <;> omega
  · cases site <;> simp [ThreadD.clOps, ThreadD.exitOff, ThreadD.vtime, Consumer.vtime,
      Consumer.exitOff, blockAt] <;> omega

/-- Every thread's operation `n` is a cluster operation at its site. -/
theorem clEvent_shape (n : Nat) : ∃ op, clEvent n = ⟨(clEvent n).pc, .cluster op⟩ := by
  rcases n with _ | _ | _ | n <;> exact ⟨_, rfl⟩

/-- The operations `0` and `2` are arrivals. -/
theorem clEvent_arrive {n : Nat} (h : n = 0 ∨ n = 2) :
    clEvent n = ⟨(clEvent n).pc, .cluster (.arrive true true)⟩ := by
  rcases h with rfl | rfl <;> rfl

/-- The operations `1` and `3` are waits. -/
theorem clEvent_wait {n : Nat} (h : n = 1 ∨ n = 3) :
    clEvent n = ⟨(clEvent n).pc, .cluster (.wait true)⟩ := by
  rcases h with rfl | rfl <;> rfl

/-- A thread in the exit stage is at its offset above `exitBase`. -/
theorem threadTime_exit {g o : Nat} {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (he : d.exitOff = some o) :
    threadTime L X g = exitBase L X + o := by
  simp [threadTime, hσ, he]

/-- A thread outside the exit stage is below `exitBase`. -/
theorem threadTime_lt_exitBase {g : Nat} {d : ThreadD} (hg : g < L.threads)
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (he : d.exitOff = none) :
    threadTime L X g < exitBase L X := by
  have h1 := baseTime_lt_exitBase (X := X) hg
  have h2 : baseTime L X g = d.vtime L g (X.tr g) := by simp [baseTime, hσ, he]
  rw [threadTime_of hσ he]
  omega

/-- **A thread with fewer cluster operations is earlier**: a thread that is dead, or has made
fewer cluster operations than a thread that has made one, has a smaller time. -/
theorem time_lt_of_clOps {g h : Nat} {dg : ThreadD} (hh : h < L.threads)
    (hσg : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some dg)) (h1 : 1 ≤ dg.clOps)
    (hσh : V5.Frame.stateAt (code L) X h (X.tr h).length = none ∨
      ∃ dh, V5.Frame.stateAt (code L) X h (X.tr h).length = some (some dh) ∧ dh.clOps < dg.clOps) :
    threadTime L X h < threadTime L X g := by
  have sg := clOps_stage dg L g (X.tr g)
  have hgpos : 1 ≤ threadTime L X g := by
    have hb : 1 ≤ exitBase L X := by simp only [exitBase]; omega
    rcases Nat.lt_or_ge dg.clOps 2 with h2 | h2
    · obtain ⟨he, hv⟩ := sg.2.1 (by omega)
      rw [threadTime_of hσg he]
      omega
    rcases Nat.lt_or_ge dg.clOps 3 with h3 | h3
    · rcases sg.2.2.1 (by omega) with ⟨he, hv⟩ | he
      · rw [threadTime_of hσg he]
        omega
      · rw [threadTime_exit hσg he]
        omega
    rcases Nat.lt_or_ge dg.clOps 4 with h4 | h4
    · rw [threadTime_exit hσg (sg.2.2.2.1 (by omega))]
      omega
    · obtain ⟨o, he, -⟩ := sg.2.2.2.2.1 h4
      rw [threadTime_exit hσg he]
      omega
  rcases hσh with hn | ⟨dh, hσh, hlt⟩
  · have h0 : threadTime L X h = 0 := by simp [threadTime, hn]
    omega
  have sh := clOps_stage dh L h (X.tr h)
  -- the time of `h`, by its count
  rcases Nat.lt_or_ge dg.clOps 2 with h2 | h2
  · obtain ⟨heg, hvg⟩ := sg.2.1 (by omega)
    obtain ⟨heh, hvh⟩ := sh.1 (by omega)
    rw [threadTime_of hσg heg, threadTime_of hσh heh]
    omega
  rcases Nat.lt_or_ge dg.clOps 3 with h3 | h3
  · have hdh : dh.clOps = 0 ∨ dh.clOps = 1 := by omega
    have hvh : dh.exitOff = none ∧ dh.vtime L h (X.tr h) ≤ 52 := by
      rcases hdh with hd | hd
      · obtain ⟨a, b⟩ := sh.1 hd
        exact ⟨a, by omega⟩
      · obtain ⟨a, b⟩ := sh.2.1 hd
        exact ⟨a, by omega⟩
    rw [threadTime_of hσh hvh.1]
    rcases sg.2.2.1 (by omega) with ⟨heg, hvg⟩ | heg
    · rw [threadTime_of hσg heg]
      omega
    · rw [threadTime_exit hσg heg]
      have := threadTime_lt_exitBase hh hσh hvh.1
      rw [threadTime_of hσh hvh.1] at this
      omega
  -- `g` is in the exit stage, past its arrival there
  have hgt : exitBase L X + 2 ≤ threadTime L X g ∧
      (4 ≤ dg.clOps → exitBase L X + 4 ≤ threadTime L X g) := by
    rcases Nat.lt_or_ge dg.clOps 4 with h4 | h4
    · rw [threadTime_exit hσg (sg.2.2.2.1 (by omega))]
      exact ⟨le_refl _, fun h => by omega⟩
    · obtain ⟨o, he, ho⟩ := sg.2.2.2.2.1 h4
      rw [threadTime_exit hσg he]
      exact ⟨by omega, fun _ => by omega⟩
  -- `h` is at most at the exit stage's wait
  have hth : threadTime L X h ≤ exitBase L X + 2 ∧
      (dh.clOps ≤ 2 → threadTime L X h ≤ exitBase L X) := by
    rcases Nat.lt_or_ge dh.clOps 2 with k2 | k2
    · have hnone : dh.exitOff = none := by
        rcases Nat.lt_or_ge dh.clOps 1 with k1 | k1
        · exact (sh.1 (by omega)).1
        · exact (sh.2.1 (by omega)).1
      have := threadTime_lt_exitBase hh hσh hnone
      exact ⟨by omega, fun _ => by omega⟩
    rcases Nat.lt_or_ge dh.clOps 3 with k3 | k3
    · rcases sh.2.2.1 (by omega) with ⟨he, -⟩ | he
      · have := threadTime_lt_exitBase hh hσh he
        exact ⟨by omega, fun _ => by omega⟩
      · rw [threadTime_exit hσh he]
        exact ⟨by omega, fun _ => by omega⟩
    · have hd3 : dh.clOps = 3 := by omega
      rw [threadTime_exit hσh (sh.2.2.2.1 hd3)]
      exact ⟨le_refl _, fun h => by omega⟩
  rcases Nat.lt_or_ge dg.clOps 4 with h4 | h4
  · have := hth.2 (by omega)
    omega
  · have := hgt.2 h4
    omega

/-- A thread of a cluster in which some thread has an event is not canceled. -/
theorem not_canceled_of_peer {K : Kernel} {A : List Assumption} {mem0 : Mem0}
    (hX : Consistent L K A mem0 X) {g h : Nat} (hg : g < L.threads) (hne : X.tr g ≠ [])
    (hc : L.clusterOfCta (h / L.block) = L.clusterOfCta (g / L.block)) : ¬ ClcCanceled L X h := by
  rintro ⟨-, r, hr⟩
  obtain ⟨i, s, ts, -, his, -⟩ := hX.clc.canceled_has_issue hr
  rw [hc] at hr
  exact hX.clc.running_not_canceled ⟨i, s, ts, his⟩ hg hne hr

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # Progress at the cluster barrier

The class of the cluster barrier: the prologue's arrival and wait and the exit's arrival and wait
(`ThreadD.AtCluster`). A pending thread steps in two ways.

* At a cluster site with its last event released (`cluster_next_steps`), it performs the
  operation, a counted extension (`Step.cluster_counted_extension`).
* With its last event a cluster operation that no record holds (`cluster_last_steps`), let it be
  the thread's operation number `n` (from 0). If some lane of its warp has made at most `n`
  operations, that lane is pending and earlier in the rank table (`time_lt_of_clOps`). Otherwise
  every lane of the warp has its operation `n` as its last event, unrecorded: a record of the warp
  holds every live lane of it, so a lane ahead would have more records than the warp
  (`ClusterLanes.countP_ownAny_le`, `rec_le_countP_ownAny`, `countP_ownAny_le_rec`). The warp's
  record is then appended (`Step.arrival_maximal`, `Step.wait_maximal`), which releases the thread
  and lowers its rank by one; its lanes have alternated arrivals and waits, by the program's
  order (`cluster_alt`, `ClusterLanes.run_laneSt`), so an arrival is accepted, and so is a wait
  whose phase has completed. A wait whose phase is open has a live thread of the cluster that has
  not arrived in it (`Step.wait_open_witness`); that thread has made at most `n` operations, so it
  is pending and earlier. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain ClusterBarrier ClusterLanes ClusterPhase

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- **Progress at a cluster site.** A pending thread at a cluster site, whose last event is
released, performs the cluster operation: a counted extension. -/
theorem cluster_next_steps (ht : ThreadFacts L X) (hub : ¬ HasUb X)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) {d : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some d)) (hat : d.AtCluster)
    (hrel : Step.Released L X g) : V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
      (rank L) X (.thread g) := by
  obtain ⟨t, hrun⟩ := V5.Frame.run_some hmax.1 hub hp
  obtain ⟨t1, u, hl, he⟩ := ht.cluster_fire hp.1 hσ hat hrun
  have hne : X.tr g ≠ [] := by
    intro h0
    simp only [V5.Frame.stateAt, h0, List.take_nil] at hσ
    cases hσ
    simp [ThreadD.AtCluster] at hat
  obtain ⟨op, hev⟩ := clEvent_shape d.clOps
  rw [hev] at he
  exact .inl (Step.cluster_counted_extension hmax.1 hp.1 hne hrel (prod_wf _)
    hrun hl he)

/-- The cluster operations of a prefix are at most those of the trace. -/
theorem clOps_take_le (es : List Event) (k : Nat) : clOps (es.take k) ≤ clOps es :=
  (List.take_sublist k es).countP_le

/-- A trace has at most one operation more than its prefix without the last event. -/
theorem clOps_le_init (es : List Event) : clOps es ≤ clOps (es.take (es.length - 1)) + 1 := by
  have h := List.take_append_drop (es.length - 1) es
  have hd : (es.drop (es.length - 1)).countP isCluster ≤ 1 :=
    List.countP_le_length.trans (by simp only [List.length_drop]; omega)
  unfold clOps
  conv_lhs => rw [← h]
  rw [List.countP_append]
  omega

/-- The last event of a trace is at its last position. -/
theorem get_last_of {g pc : Nat} {k : Kind} (h : (X.tr g).getLast? = some ⟨pc, k⟩) :
    X.get (g, (X.tr g).length - 1) = some ⟨pc, k⟩ := by
  change (X.tr g)[(X.tr g).length - 1]? = _
  rw [← List.getLast?_eq_getElem?]
  exact h

/-- A thread whose events up to some position count four cluster operations has made them. -/
theorem four_of_exit (hX : Consistent L kernel Prod mem0 X) (ht : ThreadFacts L X) (hub : ¬ HasUb X)
    {h j pc : Nat}
    (hh : h < L.threads) (he : X.get (h, j) = some ⟨pc, .exit⟩) :
    clOps ((X.tr h).take j) = 4 := by
  obtain ⟨d, hd⟩ := V5.Frame.state_of_noUb ht.sound hX ht.tracked hub he
  obtain ⟨h1, h2⟩ := ht.cl_ops hh hd
  rw [h1]
  exact (h2 _ he).2 rfl

/-- **The blocker of a cluster operation.** A thread of `g`'s cluster that has made at most `n`
cluster operations, while `g`'s last event is its operation `n`, unreleased, is pending and has a
smaller rank. -/
theorem cluster_blocker (ht : ThreadFacts L X) (hub : ¬ HasUb X)
    (hX : Consistent L kernel Prod mem0 X) {g h n : Nat} (hg : g < L.threads)
    (hh : h < L.threads) (hne : X.tr g ≠ [])
    (hc : L.clusterOfCta (h / L.block) = L.clusterOfCta (g / L.block)) {dg : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some dg)) (hdg : dg.clOps = n + 1)
    (hrel : ¬ Step.Released L X g) (hle : clOps (X.tr h) ≤ n) :
    Descent.Obl L X (.thread h) ∧ rank L X (.thread h) < rank L X (.thread g) := by
  have hn3 : n ≤ 3 := by have := (clOps_stage dg L g (X.tr g)).2.2.2.2.2; omega
  refine ⟨⟨hh, not_canceled_of_peer hX hg hne hc, fun pc hl => ?_⟩, ?_⟩
  · have h4 := four_of_exit hX ht hub hh (get_last_of hl)
    have := clOps_take_le (X.tr h) ((X.tr h).length - 1)
    omega
  · have hlt : threadTime L X h < threadTime L X g := by
      refine time_lt_of_clOps hh hσ (by omega) ?_
      cases hσh : V5.Frame.stateAt (code L) X h (X.tr h).length with
      | none => exact .inl rfl
      | some σ =>
        cases σ with
        | none => exact absurd hσh (ht.tracked h _ hh)
        | some dh =>
          refine .inr ⟨dh, rfl, ?_⟩
          have := (ht.cl_ops hh hσh).1
          rw [List.take_length] at this
          omega
    have h1 := rank_thread_le (L := L) (X := X) (g := h)
    have h2 : rank L X (.thread g) = threadTime L X g + 1 := by simp [rank, hrel]
    omega

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # Progress at an unrecorded cluster operation

A pending thread whose last event is a cluster operation that no record holds steps
(`cluster_last_steps`); see `Progress/ClusterWaits.lean` for the argument. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 PTX.V5.Core PTX.V5.Domain ClusterBarrier ClusterLanes ClusterPhase

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {P : Params} {L : Launch} {mem0 : Mem0} {X : Execution}

/-- The facts of one lane of the warp of a thread blocked at its operation `n`, when no lane of
the warp has made at most `n` operations: its last event is the operation `n`, unrecorded; it has
no exit; and its records are `n`. -/
theorem cluster_lane (ht : ThreadFacts L X) (hub : ¬ HasUb X)
    (hX : Consistent L kernel Prod mem0 X) {cta lt n : Nat} (hy : cta * L.block + lt < L.threads)
    (hn3 : n ≤ 3) (hgt : n < clOps (X.tr (cta * L.block + lt)))
    (hR : recCount L X (cta * L.block + lt) ≤
      (X.clusters (L.clusterOfCta cta)).countP (ownAny (L.rankOfCta cta * L.block + lt)))
    (hN : (X.clusters (L.clusterOfCta cta)).countP (ownAny (L.rankOfCta cta * L.block + lt)) ≤ n) :
    X.get (cta * L.block + lt, (X.tr (cta * L.block + lt)).length - 1) = some (clEvent n) ∧
      ¬ ClusterRecorded L X (cta * L.block + lt, (X.tr (cta * L.block + lt)).length - 1) ∧
      (∀ j pc, X.get (cta * L.block + lt, j) ≠ some ⟨pc, .exit⟩) ∧
      (X.clusters (L.clusterOfCta cta)).countP (ownAny (L.rankOfCta cta * L.block + lt)) = n := by
  set y := cta * L.block + lt with hydef
  -- the last event is an unrecorded operation
  have hlastY : ∃ pc op, X.get (y, (X.tr y).length - 1) = some ⟨pc, .cluster op⟩ ∧
      ¬ ClusterRecorded L X (y, (X.tr y).length - 1) := by
    by_contra hcon
    push Not at hcon
    have := countP_le_recCount (ClusterBlocking.of_consistent hX) hcon
    change clOps (X.tr y) ≤ _ at this
    omega
  obtain ⟨pc, op, hgy, hny⟩ := hlastY
  obtain ⟨dy, hdy⟩ := V5.Frame.state_of_noUb ht.sound hX ht.tracked hub hgy
  obtain ⟨hcy, hevy⟩ := ht.cl_ops hy hdy
  have hey := ((hevy _ hgy).1 rfl).1
  have hty : clOps ((X.tr y).take ((X.tr y).length - 1)) ≤ recCount L X y :=
    take_le_recCount (ClusterBlocking.of_consistent hX) y
  have hsy := clOps_le_init (X.tr y)
  have hdyn : dy.clOps = n := by omega
  refine ⟨by rw [hgy, hey, hdyn], hny, ?_, by omega⟩
  intro j pc' hj
  have h4 := four_of_exit hX ht hub hy hj
  have hjl := len_of_get hj
  have hjne : j ≠ (X.tr y).length - 1 := by
    intro he
    rw [he, hgy] at hj
    cases hj
  have hpre : clOps ((X.tr y).take j) ≤ clOps ((X.tr y).take ((X.tr y).length - 1)) := by
    have : (X.tr y).take j = ((X.tr y).take ((X.tr y).length - 1)).take j := by
      rw [List.take_take]
      congr 1
      simp only at hjl ⊢
      omega
    rw [this]
    exact clOps_take_le _ _
  omega

/-- The operations of a trace split at its last event. -/
theorem clOps_split {es : List Event} {e : Event} (h : es[es.length - 1]? = some e) :
    clOps es = clOps (es.take (es.length - 1)) + (if isCluster e then 1 else 0) := by
  have hl : es.length - 1 < es.length := (List.getElem?_eq_some_iff.mp h).1
  conv_lhs => rw [← List.take_append_drop (es.length - 1) es]
  rw [List.drop_eq_getElem_cons hl, List.drop_eq_nil_of_le (by omega)]
  have he : es[es.length - 1] = e := (List.getElem?_eq_some_iff.mp h).2
  rw [he]
  simp only [clOps, List.countP_append, List.countP_singleton]

/-- **Progress at an unrecorded cluster operation.** A pending thread whose last event is a
cluster operation that no record holds extends a maximal execution or passes to an obligation of
smaller rank. -/
theorem cluster_last_steps (hpre : Pre P L mem0) (ht : ThreadFacts L X) (hub : ¬ HasUb X)
    (hmax : Maximal L kernel Prod mem0 X) {g : Nat} (hp : V5.Frame.Pending L X g) {dg : ThreadD}
    (hσ : V5.Frame.stateAt (code L) X g (X.tr g).length = some (some dg)) {pc : Nat}
      {op : ClusterOp}
    (hlast : X.get (g, (X.tr g).length - 1) = some ⟨pc, .cluster op⟩)
    (hnready : ¬ Ready L X (g, (X.tr g).length - 1)) : V5.Descent.Steps L kernel Prod mem0
      (Descent.Obl L) (rank L) X (.thread g) := by
  have hX := hmax.1
  have hnr : ¬ ClusterRecorded L X (g, (X.tr g).length - 1) :=
    fun h => hnready (Step.ready_of_recorded hX.cluster hlast h)
  have hg := hp.1
  have hB : L.block = 384 := hpre.block
  have hCS : L.clusterSize.val = 2 := hpre.cluster
  have hG : L.grid = 1024 := hpre.grid
  have hb : 0 < L.block := by omega
  have hlen : 0 < (X.tr g).length := by
    have := len_of_get hlast
    simp only at this
    omega
  have hne : X.tr g ≠ [] := List.ne_nil_of_length_pos hlen
  have hrel : ¬ Step.Released L X g := fun hr => hnready (hr.ready pc _ hlast rfl)
  -- the last event is the thread's operation `n`
  obtain ⟨d0, hd0⟩ := V5.Frame.state_of_noUb ht.sound hX ht.tracked hub hlast
  obtain ⟨hc0, hev0⟩ := ht.cl_ops hg hd0
  have he0 := ((hev0 _ hlast).1 rfl).1
  have hcg : clOps (X.tr g) = dg.clOps := by
    have := (ht.cl_ops hg hσ).1
    rwa [List.take_length] at this
  have hsplit : clOps (X.tr g) = clOps ((X.tr g).take ((X.tr g).length - 1)) + 1 := by
    rw [clOps_split (es := X.tr g) hlast]
    rfl
  have hdg : dg.clOps = d0.clOps + 1 := by omega
  have hn3 : d0.clOps ≤ 3 := by have := (clOps_stage dg L g (X.tr g)).2.2.2.2.2; omega
  -- a thread of the cluster with at most `n` operations blocks
  have hblock : ∀ h, h < L.threads →
      L.clusterOfCta (h / L.block) = L.clusterOfCta (g / L.block) →
      clOps (X.tr h) ≤ d0.clOps → V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L)
        (rank L) X (.thread g) := fun h hh hc hle =>
    .inr ⟨X, .thread h, hmax, cluster_blocker ht hub hX hg hh hne hc hσ hdg hrel hle⟩
  have hcta : g / L.block < L.grid := by
    have : g < L.grid * L.block := hg
    rw [Nat.div_lt_iff_lt_mul hb]
    exact this
  have hlanelt : ∀ lt, lt < L.block → g / L.block * L.block + lt < L.threads := by
    intro lt hlt
    show _ < L.grid * L.block
    have : (g / L.block + 1) * L.block ≤ L.grid * L.block := Nat.mul_le_mul_right _ hcta
    nlinarith
  have hlanecta : ∀ lt, lt < L.block → (g / L.block * L.block + lt) / L.block = g / L.block := by
    intro lt hlt
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hlt, Nat.zero_add]
  by_cases hA : ∃ lt, lt < L.block ∧ lt / 32 = g % L.block / 32 ∧
      clOps (X.tr (g / L.block * L.block + lt)) ≤ d0.clOps
  · obtain ⟨lt, hlt, -, hle⟩ := hA
    exact hblock _ (hlanelt lt hlt) (by rw [hlanecta lt hlt]) hle
  push Not at hA
  -- every lane is at its operation `n`, unrecorded
  have hcl : L.clusterOfCta (g / L.block) < L.nclusters := Step.clusterOf_lt hX.cluster.1 hcta
  obtain ⟨-, -, s, hs⟩ := hX.cluster.2.2 _ hcl
  have hgeq : g / L.block * L.block + g % L.block = g := Nat.div_add_mod' g L.block
  have hgl := Step.lane_index (L := L) (cta := g / L.block) hX.cluster.1 hcta (Nat.mod_lt g hb)
  rw [hgeq] at hgl
  have hnxg : ∀ j pc', X.get (g, j) ≠ some ⟨pc', .exit⟩ := by
    intro j pc' hj
    have h4 := four_of_exit hX ht hub hg hj
    have hjl := len_of_get hj
    have hjne : j ≠ (X.tr g).length - 1 := by
      intro he
      rw [he, hlast] at hj
      cases hj
    have : (X.tr g).take j = ((X.tr g).take ((X.tr g).length - 1)).take j := by
      rw [List.take_take]
      congr 1
      simp only at hjl ⊢
      omega
    have h5 := clOps_take_le ((X.tr g).take ((X.tr g).length - 1)) j
    rw [← this] at h5
    omega
  have hglive : L.rankOfCta (g / L.block) * L.block + g % L.block ∉ s.exited :=
    lane_live hX.cluster hcl (fun j pc' => by rw [← hgl.2]; exact hnxg j pc') hs
  have hrecg : recCount L X g ≤ d0.clOps := by
    have hra : recAt L X g ((X.tr g).length - 1) = false := by
      simp only [recAt, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact .inl hnr
    have := recCount_le_take hra
    change _ ≤ clOps _ at this
    omega
  have hNg : (X.clusters (L.clusterOfCta (g / L.block))).countP
      (ownAny (L.rankOfCta (g / L.block) * L.block + g % L.block)) ≤ d0.clOps := by
    have := countP_ownAny_le_rec hX.cluster hcl hgl.1
    rw [← hgl.2] at this
    omega
  have hlane : ∀ lt, lt < L.block → lt / 32 = g % L.block / 32 →
      X.get (g / L.block * L.block + lt, (X.tr (g / L.block * L.block + lt)).length - 1) =
        some (clEvent d0.clOps) ∧
      ¬ ClusterRecorded L X (g / L.block * L.block + lt,
        (X.tr (g / L.block * L.block + lt)).length - 1) ∧
      (∀ j pc, X.get (g / L.block * L.block + lt, j) ≠ some ⟨pc, .exit⟩) ∧
      (X.clusters (L.clusterOfCta (g / L.block))).countP
        (ownAny (L.rankOfCta (g / L.block) * L.block + lt)) = d0.clOps := by
    intro lt hlt hlw
    obtain ⟨hlk, hly⟩ := Step.lane_index (L := L) (cta := g / L.block) hX.cluster.1 hcta hlt
    have hdiv : ∀ y, y < L.block →
        (L.rankOfCta (g / L.block) * L.block + y) / L.block = L.rankOfCta (g / L.block) :=
      fun y hy => by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hy,
        Nat.zero_add]
    have hmod : ∀ y, y < L.block → (L.rankOfCta (g / L.block) * L.block + y) % L.block = y :=
      fun y hy => by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
    have hNy := countP_ownAny_le (h := X.clusters (L.clusterOfCta (g / L.block)))
      (x := L.rankOfCta (g / L.block) * L.block + lt)
      (y := L.rankOfCta (g / L.block) * L.block + g % L.block) hs
      (by rw [hdiv lt hlt, hdiv _ (Nat.mod_lt g hb)])
      (by rw [hmod lt hlt, hmod _ (Nat.mod_lt g hb), hlw]) hglive
    have hRy := rec_le_countP_ownAny hX.cluster hcl hlk
    rw [← hly] at hRy
    exact cluster_lane ht hub hX (hlanelt lt hlt) hn3 (hA lt hlt hlw) hRy (by omega)
  have hw32 : g % L.block / 32 * 32 < L.block := by
    have := Nat.div_mul_le_self (g % L.block) 32
    have := Nat.mod_lt g hb
    omega
  have hlives : ∀ lt, lt < L.block → lt / 32 = g % L.block / 32 →
      L.rankOfCta (g / L.block) * L.block + lt ∉ s.exited := by
    intro lt hlt hlw
    have hly := (Step.lane_index (L := L) (cta := g / L.block) hX.cluster.1 hcta hlt).2
    exact lane_live hX.cluster hcl (fun j pc' => by
      rw [← hly]; exact (hlane lt hlt hlw).2.2.1 j pc') hs
  have hlw := Step.liveWarp_warpLanes (X := X) (s := s) (cta := g / L.block) hX.cluster.1 hcta hb
    hw32 hlives
  have hfree : ∀ lt, lt < L.block → lt / 32 = g % L.block / 32 →
      ¬ ClusterRecorded L X (g / L.block * L.block + lt,
        (X.tr (g / L.block * L.block + lt)).length - 1) :=
    fun lt hlt hlw => (hlane lt hlt hlw).2.1
  -- the lanes' statuses
  have hst : ∀ lt, lt < L.block → lt / 32 = g % L.block / 32 →
      LaneSt (L.rankOfCta (g / L.block) * L.block + lt) s
        ((X.clusters (L.clusterOfCta (g / L.block))).countP
          (ownArrival (L.rankOfCta (g / L.block) * L.block + lt)))
        ((X.clusters (L.clusterOfCta (g / L.block))).countP
          (ownWait (L.rankOfCta (g / L.block) * L.block + lt))) ∧
      (X.clusters (L.clusterOfCta (g / L.block))).countP
          (ownArrival (L.rankOfCta (g / L.block) * L.block + lt)) +
        (X.clusters (L.clusterOfCta (g / L.block))).countP
          (ownWait (L.rankOfCta (g / L.block) * L.block + lt)) = d0.clOps := by
    intro lt hlt hlw
    refine ⟨run_laneSt hs (cluster_alt hX ht hcl
      (Step.lane_index (L := L) (cta := g / L.block) hX.cluster.1 hcta hlt).1), ?_⟩
    rw [← countP_ownAny]
    exact (hlane lt hlt hlw).2.2.2
  -- the released thread ranks one lower
  have hrank : rank L X (.thread g) = threadTime L X g + 1 := by simp [rank, hrel]
  have hrecord : ∀ R : ClusterBarrier.Record EvId,
      R.refs = (Step.warpLanes L X (g / L.block) (g % L.block / 32)).map Prod.snd →
      Maximal L kernel Prod mem0 (X.withClusterRecord (L.clusterOfCta (g / L.block)) R) →
      V5.Descent.Steps L kernel Prod mem0 (Descent.Obl L) (rank L) X (.thread g) := by
    intro R hR hmaxY
    have hrelY : Step.Released L (X.withClusterRecord (L.clusterOfCta (g / L.block)) R) g :=
      Step.released_of_record hb hR hmaxY.1.cluster hlast
    refine .inr ⟨_, .thread g, hmaxY, hp, ?_⟩
    rw [rank_released hrelY, hrank]
    exact Nat.lt_succ_self _
  by_cases hpar : d0.clOps = 0 ∨ d0.clOps = 2
  · -- an arrival: every lane has waited for each earlier arrival, so the record is accepted
    have hev := clEvent_arrive hpar
    have hlastA : ∀ lt, lt < L.block → lt / 32 = g % L.block / 32 →
        X.get (g / L.block * L.block + lt, (X.tr (g / L.block * L.block + lt)).length - 1) =
          some ⟨(clEvent d0.clOps).pc, .cluster (.arrive true true)⟩ := by
      intro lt hlt hlw
      rw [← hev]
      exact (hlane lt hlt hlw).1
    have hacc : ∃ t, ClusterBarrier.run L.block (L.clusterSizeAt (L.clusterOfCta (g / L.block))) {}
        (X.clusters (L.clusterOfCta (g / L.block)) ++
          [Step.warpArrival L X (g / L.block) (g % L.block / 32) true]) = .done t := by
      suffices hok : ∀ j ∈ (Step.warpLanes L X (g / L.block) (g % L.block / 32)).map Prod.fst,
          ¬ Locked j s by
        obtain ⟨t, ht⟩ := record_arrival_done (rel := true) hlw hok
        refine ⟨t, ?_⟩
        rw [ClusterBarrier.run_append, hs]
        simp only [ClusterBarrier.run, Step.warpArrival, ht]
      intro j hj
      obtain ⟨p, hpm, rfl⟩ := List.mem_map.mp hj
      obtain ⟨lt, hlt, hlw', rfl⟩ := Step.mem_warpLanes hpm
      obtain ⟨hst', hsum⟩ := hst lt hlt hlw'
      have heq : (X.clusters (L.clusterOfCta (g / L.block))).countP
            (ownArrival (L.rankOfCta (g / L.block) * L.block + lt)) =
          (X.clusters (L.clusterOfCta (g / L.block))).countP
            (ownWait (L.rankOfCta (g / L.block) * L.block + lt)) := by
        have := hst'.1
        have := hst'.2.1
        rcases hpar with h | h <;> omega
      rw [heq] at hst'
      exact LaneSt.not_arrived (sound_run sound_empty hs) hst'
    exact hrecord _ rfl (Step.arrival_maximal hmax hcta hlastA hfree hacc (prod_wf _))
  -- a wait: every lane arrived last in phase `(n - 1) / 2` and has not waited since
  have hpar' : d0.clOps = 1 ∨ d0.clOps = 3 := by omega
  have hev := clEvent_wait hpar'
  have hlastW : ∀ lt, lt < L.block → lt / 32 = g % L.block / 32 →
      X.get (g / L.block * L.block + lt, (X.tr (g / L.block * L.block + lt)).length - 1) =
        some ⟨(clEvent d0.clOps).pc, .cluster (.wait true)⟩ := by
    intro lt hlt hlw
    rw [← hev]
    exact (hlane lt hlt hlw).1
  have hlaneA : ∀ lt, lt < L.block → lt / 32 = g % L.block / 32 →
      s.lastArrival (L.rankOfCta (g / L.block) * L.block + lt) = some ((d0.clOps - 1) / 2) := by
    intro lt hlt hlw
    obtain ⟨⟨hwa, haw, hla, -⟩, hsum⟩ := hst lt hlt hlw
    have hlk := (Step.lane_index (L := L) (cta := g / L.block) hX.cluster.1 hcta hlt).1
    have hlc := run_last_count sound_empty (by simp [LastCount, weight]) hs hlk
      (hlives lt hlt hlw)
    have hwt := run_weight sound_empty hs hlk (hlives lt hlt hlw)
    have hw0 : weight (L.rankOfCta (g / L.block) * L.block + lt) ({} : State) = 0 := by
      simp [weight]
    unfold LastCount at hlc
    rw [hwt, hw0] at hlc
    rw [hlc]
    split
    · omega
    · congr 1
      omega
  by_cases hph : (d0.clOps - 1) / 2 < s.phase
  · -- the phase has completed: the record is accepted
    have hacc : ∃ t, ClusterBarrier.run L.block (L.clusterSizeAt (L.clusterOfCta (g / L.block))) {}
        (X.clusters (L.clusterOfCta (g / L.block)) ++
          [Step.warpWait L X (g / L.block) (g % L.block / 32)]) = .done t := by
      suffices hok : ∀ j ∈ (Step.warpLanes L X (g / L.block) (g % L.block / 32)).map Prod.fst,
          ∃ p, s.lastArrival j = some p ∧ p < s.phase by
        obtain ⟨t, ht⟩ := record_wait_done hlw hok
        refine ⟨t, ?_⟩
        rw [ClusterBarrier.run_append, hs]
        simp only [ClusterBarrier.run, Step.warpWait, ht]
      intro j hj
      obtain ⟨p, hpm, rfl⟩ := List.mem_map.mp hj
      obtain ⟨lt, hlt, hlw', rfl⟩ := Step.mem_warpLanes hpm
      exact ⟨_, hlaneA lt hlt hlw', hph⟩
    exact hrecord _ rfl (Step.wait_maximal hmax hcta hlastW hfree hacc (prod_wf _))
  -- the phase is open: a live thread of the cluster has not arrived in it
  push Not at hph
  have hsound := sound_run sound_empty hs
  have hglast := hlaneA (g % L.block) (Nat.mod_lt g hb) rfl
  have hle := hsound.2 _ _ hglast
  have hopen : s.lastArrival (L.rankOfCta (g / L.block) * L.block + g % L.block) =
      some s.phase := by
    rw [hglast]
    congr 1
    omega
  obtain ⟨h', hh'K, -, hcnt⟩ := Step.wait_open_witness hs hopen
  obtain ⟨hwa, -, -, -⟩ := run_laneSt (x := h') hs (cluster_alt hX ht hcl hh'K)
  have hR := rec_le_countP_ownAny hX.cluster hcl hh'K
  rw [countP_ownAny] at hR
  have hh : L.clusterStart (L.clusterOfCta (g / L.block)) * L.block + h' < L.threads := by
    have h1 : L.clusterOfCta (g / L.block) < 512 := by
      have := hcl
      rw [hpre.oneDimLaunch.1.2.2.2.1, hG, hCS] at this
      exact this
    have h2 : h' < 768 := by
      have := hh'K
      rw [Launch.oneDim_clusterSizeAt hpre.oneDimLaunch.1, hB, hCS] at this
      exact this
    show _ < L.grid * L.block
    rw [clusterStart_eq hpre]
    generalize L.clusterOfCta (g / L.block) = c at h1 ⊢
    rw [hG, hB]
    omega
  have hty := take_le_recCount (ClusterBlocking.of_consistent hX)
    (L.clusterStart (L.clusterOfCta (g / L.block)) * L.block + h')
  have hsy := clOps_le_init (X.tr (L.clusterStart (L.clusterOfCta (g / L.block)) * L.block + h'))
  refine hblock _ hh (clusterOf_lane hcl hh'K) ?_
  change clOps _ ≤ _ at hty
  omega

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

section
/-! # An open thread ranks below a pending paired request

A paired Tensor Memory request and a register request rank above every thread
(`exitBase + 20`, `Descent.lean`), so an open obligation of a thread (outside the exit stage, or
in it at an offset of at most 10) is of smaller rank. A pending request passes to the thread that
issued it. -/

namespace PTX.Kernels.Fp16Gemm8192.Proof.Progress

open PTX PTX.V5 Classical

noncomputable section

set_option linter.unusedSectionVars false
variable [CodeParams]

variable {L : Launch} {X : Execution}

/-- The offsets of the exit stage are at most 10. -/
theorem exitOff_le {d : ThreadD} {o : Nat} (h : d.exitOff = some o) : o ≤ 10 := by
  rcases d with ⟨site, w⟩ | (⟨site, m, n, q, cp, r, x⟩ | ⟨site, w, q, fp, ap, cp, r, x⟩ |
      ⟨site, ap, cp, r, x⟩ | ⟨site, mm, n, m', n', cp, ap, resp, x, acc, base⟩)
  · simp [ThreadD.exitOff] at h
  · cases site <;> simp_all [ThreadD.exitOff, Loader.exitOff] <;> omega
  · cases site <;> simp_all [ThreadD.exitOff, Mma.exitOff] <;> omega
  · cases site <;> simp_all [ThreadD.exitOff, Scheduler.exitOff] <;> omega
  · cases site <;> simp_all [ThreadD.exitOff, Consumer.exitOff] <;> omega

/-- A thread's time is at most the exit stage's last offset above `exitBase`. -/
theorem threadTime_le_exitBase {g : Nat} (hg : g < L.threads) :
    threadTime L X g ≤ exitBase L X + 10 := by
  cases hσ : V5.Frame.stateAt (code L) X g (X.tr g).length with
  | none => simp [threadTime, hσ]
  | some σ =>
    cases σ with
    | none => simp [threadTime, hσ]
    | some d =>
      cases hx : d.exitOff with
      | none =>
        have := threadTime_lt_exitBase (X := X) hg hσ hx
        omega
      | some o =>
        rw [threadTime_exit hσ hx]
        have := exitOff_le hx
        omega

/-- An open obligation of a thread ranks below a pending Tensor Memory request. -/
theorem rank_thread_lt_tmem {g : Nat} (hg : g < L.threads) :
    rank L X (.thread g) < rank L X .tmem := by
  have h1 := rank_thread_le (L := L) (X := X) (g := g)
  have h2 := threadTime_le_exitBase (X := X) hg
  simp only [rank] at h1 ⊢
  omega

end

end PTX.Kernels.Fp16Gemm8192.Proof.Progress
end

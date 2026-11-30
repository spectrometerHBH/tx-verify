-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Contracts
public import Kernels.Fp16Gemm8192.Proof.Progress.Descent
public import Lemmas.Step.Drain
public import Lemmas.Step.MmaDrain
public import Lemmas.Step.TensorDrain

public section

/-! # Asynchronous obligations of a maximal execution

The kernel's assumptions constrain no execution (`prod_wfFree`), so every asynchronous stage
the model allows to complete has completed in a maximal execution (`Lemmas/Step/Drain`). A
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

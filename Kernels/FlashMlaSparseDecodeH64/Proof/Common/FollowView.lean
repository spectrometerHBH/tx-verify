-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Follow
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Table
public import Kernels.FlashMlaSparseDecodeH64.Proof.Common.Time

public section

/-! # The body of the following premise

The following premise and time table for the native thread machine. -/

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Proof
open PTX

theorem follow_site_iff {P : Params} {L : Launch} {X : Execution} :
    Follow P L X ↔
      ∀ g < L.threads, ∀ k, V5.Frame.FollowedAt (threadSite P L) (table P L).J X g k :=
  Iff.rfl

theorem follow_iff {P : Params} {L : Launch} {X : Execution} :
    Follow P L X ↔
      ∀ g < L.threads, ∀ k, threadStateAt P L X g k ≠ some none ∧
        ∀ d, threadStateAt P L X g k = some (some d) → (table P L).J g d :=
  Iff.rfl

/-- The glued time table is the thread machine with `time`. -/
theorem timed_eq {P : Params} {L : Launch} : timed P L = ⟨threadSite P L, time P L⟩ := by
  unfold timed
  rfl

/-- The time of a thread, expressed using the role proofs' trace state. -/
theorem threadTime_eq_stateAt {P : Params} {L : Launch} {X : Execution} {g : Nat} :
    V5.Progress.threadTime (timed P L) X g =
      match threadStateAt P L X g (X.tr g).length with
      | some (some d) => time P L g d
      | some none => 0
      | none =>
        match threadStateAt P L X g ((X.tr g).length - 1) with
        | some (some d) => time P L g d + 1
        | _ => 0 := by
  rw [timed_eq]
  unfold V5.Progress.threadTime threadStateAt
  dsimp only
  rcases V5.Frame.stateAt (threadSite P L) X g (X.tr g).length with _ | _ | d
  · rcases V5.Frame.stateAt (threadSite P L) X g ((X.tr g).length - 1) with _ | _ | d <;> rfl
  · rfl
  · rfl

/-- At a followed state, the lane's time is the schedule slot of that state. -/
theorem threadTime_of_state {P : Params} {L : Launch} {X : Execution} {g : Nat}
    {d : (thread P L g).D}
    (hσ : threadStateAt P L X g (X.tr g).length = some (some d)) :
    V5.Progress.threadTime (timed P L) X g = time P L g d := by
  rw [timed_eq]
  exact V5.Progress.threadTime_of hσ

end PTX.Kernels.FlashMlaSparseDecodeH64.Proof

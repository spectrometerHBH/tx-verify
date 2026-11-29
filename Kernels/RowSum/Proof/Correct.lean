-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.RowSum.Spec
public import Kernels.RowSum.Assumptions
import Kernels.RowSum.Proof.Thread.Facts
import Kernels.RowSum.Proof.Safety.Goal
import Kernels.RowSum.Proof.Progress.Goal
import Kernels.RowSum.Proof.Bound.Goal
import Kernels.RowSum.Proof.Result.Final
import Lemmas.V5.Contracts
import Lemmas.Kernel.Existence

public section

/-! # `row_sum`: the kernel's correctness (v5 `CorrectBundle`) -/

namespace PTX.Kernels.RowSum.Proof
open PTX PTX.Proof PTX.V5

local notation "Prod" => [Assumptions.idealAdd]

variable {L : Launch} {A B M K : Nat} {x : Nat → ℝ} {mem0 : Mem0}

/-- The launches `Pre` describes are ones the kernel's declarations admit (CORRECT-LAUNCH). -/
theorem valid {L : Launch} {A B M K : Nat} {x : Nat → ℝ} {mem0 : Mem0}
    (hpre : Pre L A B M K x mem0) : L.Valid kernel := by
  refine ⟨Launch.oneDimLaunch_clusterGridValid hpre.oneDimLaunch, fun n h => ?_,
    fun n h => ?_, fun name p v h => ?_⟩
  all_goals first
    | (have hk : kernel.maxThreads = none := rfl; rw [hk] at h; cases h)
    | (have hk : kernel.reqThreads = none := rfl; rw [hk] at h; cases h)
    | (have hk : kernel.ptrParams = [] := rfl; rw [hk] at h; cases h)

/-- **The kernel is correct** on every launch that satisfies its precondition. -/
theorem correct (hpre : Pre L A B M K x mem0) :
    Correct kernel Prod L mem0 (Post L B M K x mem0) :=
  let hsafe : SafeGoal kernel Prod L mem0 := ⟨rfl, fun _ hX => safe hpre (threadFacts hpre hX) hX⟩
  CorrectBundle.toCorrect
    { tcGroup := fun _ => hsafe.1
      safe := fun _ => hsafe.2
      progress := fun _ => progress (codeFacts hpre) (fun _ hX => threadFacts hpre hX) hsafe
      terminates := fun _ => bound (codeFacts hpre) fun _ hX => threadFacts hpre hX
      result := fun _ => result hpre fun _ hX => threadFacts hpre hX }

/-- The correctness theorem is non-vacuous: its model admits a completed execution. -/
theorem completed_execution (hpre : Pre L A B M K x mem0) :
    ∃ X, Consistent L kernel Prod mem0 X ∧ Complete L X :=
  (correct hpre).complete_exists (valid hpre) (by
    simp [Assumptions.idealAdd, Assumption.idealReal])

/-- A completed execution and output satisfying this kernel's postcondition exist. -/
theorem realizable_result (hpre : Pre L A B M K x mem0) :
    ∃ X mf, Consistent L kernel Prod mem0 X ∧ Complete L X ∧
      IsFinal L mem0 X mf ∧ Post L B M K x mem0 mf :=
  (correct hpre).output_exists (valid hpre) (by
    simp [Assumptions.idealAdd, Assumption.idealReal])

end PTX.Kernels.RowSum.Proof

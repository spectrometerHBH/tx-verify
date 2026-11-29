-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.RowSum.Spec
public import Kernels.RowSum.Assumptions
import Kernels.RowSum.Proof.Contracts
import Kernels.RowSum.Proof.Ref.Thread
import Kernels.RowSum.Proof.Top.Safety
import Kernels.RowSum.Proof.Top.Result
import Lemmas.V5.Contracts
import Lemmas.Kernel.Existence

public section

/-! # `row_sum`: v5.3 contract assembly -/

namespace PTX.Kernels.RowSum.Proof
open PTX PTX.V5

local notation "Prod" => [Assumptions.idealAdd]

variable {L : Launch} {A B M K : Nat} {x : Nat → ℝ} {mem0 : Mem0}

/-- The launches `Pre` describes are ones the kernel's declarations admit (CORRECT-LAUNCH). -/
theorem valid (hpre : Pre L A B M K x mem0) : L.Valid kernel := by
  refine ⟨Launch.oneDimLaunch_clusterGridValid hpre.oneDimLaunch, fun n h => ?_,
    fun n h => ?_, fun name p v h => ?_⟩
  all_goals first
    | (have hk : kernel.maxThreads = none := rfl; rw [hk] at h; cases h)
    | (have hk : kernel.reqThreads = none := rfl; rw [hk] at h; cases h)
    | (have hk : kernel.ptrParams = [] := rfl; rw [hk] at h; cases h)

/-- **The kernel is correct** on every launch that satisfies its precondition. -/
theorem correct (hpre : Pre L A B M K x mem0) :
    Correct kernel Prod L mem0 (Post L B M K x mem0) :=
  let tb := threadBundle hpre
  let hsafe := safe_goal hpre tb.facts
  CorrectBundle.toCorrect
    { tcGroup := fun _ => hsafe.1
      safe := fun _ => hsafe.2
      progress := fun _ => tb.progress hsafe
      terminates := fun _ => tb.bound
      result := fun _ => result_goal hpre tb.facts }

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

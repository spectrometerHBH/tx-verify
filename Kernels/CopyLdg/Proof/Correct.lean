-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.CopyLdg.Spec
public import Kernels.CopyLdg.Assumptions
import Kernels.CopyLdg.Proof.Contracts
import Kernels.CopyLdg.Proof.Ref.Thread
import Kernels.CopyLdg.Proof.Top.Safety
import Kernels.CopyLdg.Proof.Top.Result
import Lemmas.V5.Contracts
import Lemmas.Kernel.Existence

public section

/-! # `copy_ldg`: v5 contract assembly -/

namespace PTX.Kernels.CopyLdg.Proof
open PTX PTX.V5

local notation "Nc" => [Assumptions.ncInput]

noncomputable section

variable {L : Launch} {A B N : Nat} {x : Nat → Value} {mem0 : Mem0}

theorem valid (hpre : Pre L A B N x mem0) : L.Valid kernel := by
  refine ⟨Launch.oneDimLaunch_clusterGridValid hpre.oneDimLaunch, fun n h => ?_, fun n h => ?_,
    fun name p v h => ?_⟩
  all_goals first
    | (have hk : kernel.maxThreads = none := rfl; rw [hk] at h; cases h)
    | (have hk : kernel.reqThreads = none := rfl; rw [hk] at h; cases h)
    | (have hk : kernel.ptrParams = [] := rfl; rw [hk] at h; cases h)

/-- **Correctness of `copy_ldg`** under the assumption `nc-read-only`. -/
theorem correct (hpre : Pre L A B N x mem0) :
    Correct kernel Nc L mem0 (Post L B N x mem0) :=
  let tb := threadBundle hpre
  let hsafe := safe_goal hpre tb.facts
  CorrectBundle.toCorrect
    { tcGroup := fun _ => hsafe.1
      safe := fun _ => hsafe.2
      progress := fun _ => tb.progress hsafe
      terminates := fun _ => tb.bound
      result := fun _ => result_goal hpre tb.facts }

theorem completed_execution (hpre : Pre L A B N x mem0) :
    ∃ X, Consistent L kernel Nc mem0 X ∧ Complete L X :=
  (correct hpre).complete_exists (valid hpre)
    (by simp [Assumptions.ncInput, Assumption.ncReadOnly, Execution.get, Execution.empty])

theorem realizable_result (hpre : Pre L A B N x mem0) :
    ∃ X mf, Consistent L kernel Nc mem0 X ∧ Complete L X ∧
      IsFinal L mem0 X mf ∧ Post L B N x mem0 mf :=
  (correct hpre).output_exists (valid hpre)
    (by simp [Assumptions.ncInput, Assumption.ncReadOnly, Execution.get, Execution.empty])

end

end PTX.Kernels.CopyLdg.Proof

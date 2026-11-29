-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.CopyDynamic.Spec
import Kernels.CopyDynamic.Proof.Contracts
import Kernels.CopyDynamic.Proof.Ref.Thread
import Kernels.CopyDynamic.Proof.Top.Safety
import Kernels.CopyDynamic.Proof.Top.Result
import Lemmas.V5.Contracts
import Lemmas.Kernel.Existence

public section

/-! # `copy_dynamic`: v5 contract assembly -/

namespace PTX.Kernels.CopyDynamic.Proof
open PTX PTX.V5

theorem valid {L : Launch} {A B N : Nat} {x : Nat → Value} {mem0 : Mem0}
    (hpre : Pre L A B N x mem0) : L.Valid kernel := by
  refine ⟨Launch.oneDimLaunch_clusterGridValid hpre.oneDimLaunch, fun n h => ?_,
    fun n h => ?_, fun name p v h => ?_⟩
  all_goals first
    | (have hk : kernel.maxThreads = none := rfl; rw [hk] at h; cases h)
    | (have hk : kernel.reqThreads = none := rfl; rw [hk] at h; cases h)
    | (have hk : kernel.ptrParams = [] := rfl; rw [hk] at h; cases h)

/-- **The kernel is correct** on every launch that satisfies its precondition. -/
theorem correct {L : Launch} {A B N : Nat} {x : Nat → Value} {mem0 : Mem0}
    (hpre : Pre L A B N x mem0) : Correct kernel [] L mem0 (Post L B N x mem0) :=
  let tb := threadBundle hpre
  let hsafe := safe_goal hpre tb.facts
  CorrectBundle.toCorrect
    { tcGroup := fun _ => hsafe.1
      safe := fun _ => hsafe.2
      progress := fun _ => tb.progress hsafe
      terminates := fun _ => tb.bound
      result := fun _ => result_goal hpre tb.facts }

theorem completed_execution {L : Launch} {A B N : Nat} {x : Nat → Value} {mem0 : Mem0}
    (hpre : Pre L A B N x mem0) :
    ∃ X, Consistent L kernel [] mem0 X ∧ Complete L X :=
  (correct hpre).complete_exists (valid hpre) (by simp)

theorem realizable_result {L : Launch} {A B N : Nat} {x : Nat → Value} {mem0 : Mem0}
    (hpre : Pre L A B N x mem0) :
    ∃ X mf, Consistent L kernel [] mem0 X ∧ Complete L X ∧
      IsFinal L mem0 X mf ∧ Post L B N x mem0 mf :=
  (correct hpre).output_exists (valid hpre) (by simp)

end PTX.Kernels.CopyDynamic.Proof

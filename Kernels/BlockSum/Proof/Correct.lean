-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.BlockSum.Spec
public import Kernels.BlockSum.Assumptions
import Kernels.BlockSum.Proof.Ref.Thread
import Kernels.BlockSum.Proof.Safety.Safe
import Kernels.BlockSum.Proof.Progress.Threads
import Kernels.BlockSum.Proof.Bound
import Kernels.BlockSum.Proof.Result.Final
import Lemmas.V5.Contracts
import Lemmas.Kernel.Existence

public section

/-! # `block_sum`: the kernel's correctness (Pure-PCC v5.3 `CorrectBundle`) -/

namespace PTX.Kernels.BlockSum.Proof
open PTX PTX.Proof PTX.V5

local notation "Prod" => [Assumptions.idealAdd]

/-- The launches `Pre` describes are ones the kernel's declarations admit (CORRECT-LAUNCH). -/
theorem valid {L : Launch} {A B : Nat} {x : Nat → ℝ} {mem0 : Mem0} (hpre : Pre L A B x mem0) :
    L.Valid kernel := by
  refine ⟨Launch.oneDimLaunch_clusterGridValid hpre.oneDimLaunch, fun n h => ?_,
    fun n h => ?_, fun name p v h => ?_⟩
  all_goals first
    | (have hk : kernel.maxThreads = none := rfl; rw [hk] at h; cases h)
    | (have hk : kernel.reqThreads = none := rfl; rw [hk] at h; cases h)
    | (have hk : kernel.ptrParams = [] := rfl; rw [hk] at h; cases h)

/-- **The kernel is correct** on every launch that satisfies its precondition. -/
theorem correct {L : Launch} {A B : Nat} {x : Nat → ℝ} {mem0 : Mem0} (hpre : Pre L A B x mem0) :
    Correct kernel Prod L mem0 (Post L B x mem0) :=
  let hsafe : SafeGoal kernel Prod L mem0 := ⟨rfl, fun _ hX => safe hpre hX (thread_facts hpre hX)⟩
  CorrectBundle.toCorrect
    { tcGroup := fun _ => hsafe.1
      safe := fun _ => hsafe.2
      progress := fun _ => progress_goal hpre (fun _ hX => thread_facts hpre hX) hsafe
      terminates := fun _ => bound_goal hpre (fun _ hX => thread_facts hpre hX)
      result := fun _ _ _ hX hc hfin => result hpre hX (thread_facts hpre hX) hc hfin }

/-- The correctness theorem is non-vacuous: its model admits a completed execution. -/
theorem completed_execution {L : Launch} {A B : Nat} {x : Nat → ℝ} {mem0 : Mem0}
    (hpre : Pre L A B x mem0) :
    ∃ X, Consistent L kernel Prod mem0 X ∧ Complete L X :=
  (correct hpre).complete_exists (valid hpre) (by
    simp [Assumptions.idealAdd, Assumption.idealReal])

/-- A completed execution and output satisfying this kernel's postcondition exist. -/
theorem realizable_result {L : Launch} {A B : Nat} {x : Nat → ℝ} {mem0 : Mem0}
    (hpre : Pre L A B x mem0) :
    ∃ X mf, Consistent L kernel Prod mem0 X ∧ Complete L X ∧
      IsFinal L mem0 X mf ∧ Post L B x mem0 mf :=
  (correct hpre).output_exists (valid hpre) (by
    simp [Assumptions.idealAdd, Assumption.idealReal])

end PTX.Kernels.BlockSum.Proof

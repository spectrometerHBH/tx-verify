-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TcGemm.Spec
import Kernels.TcGemm.Proof.Ref.Thread
import Kernels.TcGemm.Proof.Safety.Safe
import Kernels.TcGemm.Proof.Progress.Threads
import Kernels.TcGemm.Proof.Bound
import Kernels.TcGemm.Proof.Result.Final
import Lemmas.V5.Contracts
import Lemmas.Kernel.Existence

public section

/-! # The kernel's correctness

Assembled via `PTX.V5.CorrectBundle`. -/

namespace PTX.Kernels.TcGemm.Proof
open PTX PTX.Proof PTX.V5

/-- The launches `Pre` describes are ones the kernel's declarations admit (CORRECT-LAUNCH). -/
theorem valid {L : Launch} {A B D : Nat} {a b : Nat → Nat → Int} {mem0 : Mem0}
    (hpre : Pre L A B D a b mem0) :
    L.Valid kernel := by
  refine ⟨Launch.oneDimLaunch_clusterGridValid hpre.oneDimLaunch, fun n h => ?_, fun n h => ?_,
    fun name p v h => ?_⟩
  all_goals first
    | (have hk : kernel.maxThreads = none := rfl; rw [hk] at h; cases h)
    | (have hk : kernel.reqThreads = none := rfl; rw [hk] at h; cases h)
    | (have hk : kernel.ptrParams = [] := rfl; rw [hk] at h; cases h)

/-- **The kernel is correct** on every launch that satisfies its precondition. -/
theorem correct {L : Launch} {A B D : Nat} {a b : Nat → Nat → Int} {mem0 : Mem0}
    (hpre : Pre L A B D a b mem0) : Correct kernel [] L mem0 (Post D a b mem0) :=
  CorrectBundle.toCorrect
    { tcGroup := fun _ => rfl
      safe := fun _ _ hX => safe hpre (thread_facts hpre hX) hX
      progress := fun _ =>
        progress_goal hpre (fun _ hX => thread_facts hpre hX)
          ⟨rfl, fun _ hX => safe hpre (thread_facts hpre hX) hX⟩
      terminates := fun _ => bound_goal hpre fun _ hX => thread_facts hpre hX
      result := fun _ _ _ hX hc hfin => result hpre (thread_facts hpre hX) hX hc hfin }

/-- The correctness theorem is non-vacuous: its model admits a completed execution. -/
theorem completed_execution {L : Launch} {A B D : Nat} {a b : Nat → Nat → Int} {mem0 : Mem0}
    (hpre : Pre L A B D a b mem0) :
    ∃ X, Consistent L kernel [] mem0 X ∧ Complete L X :=
  (correct hpre).complete_exists (valid hpre) (by simp)

/-- A completed execution and output satisfying this kernel's postcondition exist. -/
theorem realizable_result {L : Launch} {A B D : Nat} {a b : Nat → Nat → Int} {mem0 : Mem0}
    (hpre : Pre L A B D a b mem0) :
    ∃ X mf, Consistent L kernel [] mem0 X ∧ Complete L X ∧
      IsFinal L mem0 X mf ∧ Post D a b mem0 mf :=
  (correct hpre).output_exists (valid hpre) (by simp)

end PTX.Kernels.TcGemm.Proof

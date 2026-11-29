-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.RmsNorm.Spec
public import Kernels.RmsNorm.Assumptions
import Kernels.RmsNorm.Proof.Ref.Thread
import Kernels.RmsNorm.Proof.Safety.Safe
import Kernels.RmsNorm.Proof.Progress.Threads
import Kernels.RmsNorm.Proof.Bound
import Kernels.RmsNorm.Proof.Result.Final
import Lemmas.Kernel.Existence

public section

/-! # The kernel's correctness

The four conclusions, each from the launch's precondition and the thread facts of every
consistent execution (`thread_facts`): no consistent execution is unsafe (`safe`), every maximal
execution is complete (`progress_goal`), consistent executions have bounded size (`bound_goal`),
and a complete execution leaves the specified output (`result`). Together they are `Correct`
(`PTX.correct_of`). -/

namespace PTX.Kernels.RmsNorm.Proof
open PTX PTX.Proof

local notation "Prod" => [Assumptions.idealArith, Assumptions.exactApprox]

/-- The launches `Pre` describes are ones the kernel's declarations admit (CORRECT-LAUNCH). -/
theorem valid {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) :
    L.Valid kernel := by
  refine ⟨Launch.oneDimLaunch_clusterGridValid hpre.hyp.oneDimLaunch, fun n h => ?_, fun n h => ?_,
    fun name p v h => ?_⟩
  · have hk : kernel.maxThreads = some 256 := rfl
    rw [hk, Option.some.injEq] at h
    rw [hpre.hyp.block, ← h]
  all_goals first
    | (have hk : kernel.reqThreads = none := rfl; rw [hk] at h; cases h)
    | (have hk : kernel.ptrParams = [] := rfl; rw [hk] at h; cases h)

/-- **The kernel is correct** on every launch that satisfies its precondition. -/
theorem correct {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) :
    Correct kernel Prod L mem0 (Post P mem0) :=
  correct_of ⟨tcGroupUniform, fun _ hX => safe hpre hX (thread_facts hpre hX)⟩
    (progress_goal hpre noTma fun _ hX => thread_facts hpre hX)
    (bound_goal fun _ hX => thread_facts hpre hX)
    (fun _ _ hX hc hfin => result hpre hX (thread_facts hpre hX) hc hfin)

/-- The correctness theorem is non-vacuous: its model admits a completed execution. -/
theorem completed_execution {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) :
    ∃ X, Consistent L kernel Prod mem0 X ∧ Complete L X :=
  (correct hpre).complete_exists (valid hpre)
    (by simp [Assumptions.idealArith, Assumption.idealReal, Assumptions.exactApprox,
      Assumption.approxExact])

/-- A completed execution and output satisfying this kernel's postcondition exist. -/
theorem realizable_result {P : Params} {L : Launch} {mem0 : Mem0} (hpre : Pre P L mem0) :
    ∃ X mf, Consistent L kernel Prod mem0 X ∧ Complete L X ∧
      IsFinal L mem0 X mf ∧ Post P mem0 mf :=
  (correct hpre).output_exists (valid hpre)
    (by simp [Assumptions.idealArith, Assumption.idealReal, Assumptions.exactApprox,
      Assumption.approxExact])

end PTX.Kernels.RmsNorm.Proof

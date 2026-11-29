-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Spec
public import Kernels.FlashKdaFwd.Assumptions
import Kernels.FlashKdaFwd.Proof.Contracts
import Kernels.FlashKdaFwd.Proof.Ref.Assembly_Main
import Kernels.FlashKdaFwd.Proof.Top.Reading

public section

namespace PTX.Kernels.FlashKdaFwd.Proof
open PTX
noncomputable section

/-- The FlashKDA forward recurrence kernel is safe, makes progress, terminates and writes the
outputs and the final state that `Post` specifies. -/
theorem correct {P : Params} {L : Launch} {mem0 : Mem0}
    (hpre : Pre P L mem0) : Correct kernel Assumptions.all L mem0 (Post P mem0) :=
  Top.correct_of_contracts hpre (Ref.Assembly.contracts hpre)

/-- The model admits a completed execution. -/
theorem completed_execution {P : Params} {L : Launch} {mem0 : Mem0}
    (hpre : Pre P L mem0) :
    ∃ X, Consistent L kernel Assumptions.all mem0 X ∧ Complete L X :=
  Top.completed_execution_of_correct hpre (correct hpre)

/-- A completed execution with the specified final memory exists. -/
theorem realizable_result {P : Params} {L : Launch} {mem0 : Mem0}
    (hpre : Pre P L mem0) :
    ∃ X mf, Consistent L kernel Assumptions.all mem0 X ∧ Complete L X ∧
      IsFinal L mem0 X mf ∧ Post P mem0 mf :=
  Top.realizable_result_of_correct hpre (correct hpre)

end
end PTX.Kernels.FlashKdaFwd.Proof

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.RmsNorm.Proof.Contracts
import Lemmas.Kernel.Correct

public section

/-! # Consistent executions have bounded size

Each thread performs at most `80 * (P.Bt + 1) + 1` counted events (`ThreadFacts.count_le`) and
issues no bulk copy (`ThreadFacts.noTma`). -/

namespace PTX.Kernels.RmsNorm.Proof
open PTX PTX.Proof

noncomputable section

local notation "Prod" => [Assumptions.idealArith, Assumptions.exactApprox]

/-- **Consistent executions have bounded size.** -/
theorem bound_goal {Pcs : SitePcs} {P : Params} {L : Launch} {mem0 : Mem0}
    (ht : ∀ X, Consistent L kernel Prod mem0 X → ThreadFacts Pcs P L X) :
    BoundGoal kernel Prod L mem0 :=
  terminates_of_count (80 * (P.Bt + 1) + 3)
    (fun X hX g hg => (ht X hX).count_le g hg)
    (fun X hX _ _ hb => absurd hb (noTma_of_consistent (ht X hX).noTma hX).not_copy)

end
end PTX.Kernels.RmsNorm.Proof

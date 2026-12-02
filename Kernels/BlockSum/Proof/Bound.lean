-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.BlockSum.Proof.Contracts
import Lemmas.Kernel.Correct
import Lemmas.Exec.Execution.NoTma

public section

/-! # Consistent executions have bounded size

Each thread performs at most 263 counted events (`ThreadFacts.count_le`), and the kernel has no
asynchronous copies (`kernel.NoTma`). -/

namespace PTX.Kernels.BlockSum.Proof

open PTX PTX.Proof

noncomputable section

local notation "Prod" => [Assumptions.idealAdd]

variable {P : SitePcs} {L : Launch} {A B : Nat} {x : Nat → ℝ} {mem0 : Mem0}

/-- **Consistent executions have bounded size.** -/
theorem bound_goal (_hpre : Pre L A B x mem0)
    (hT : ∀ X, Consistent L kernel Prod mem0 X → ThreadFacts P A B L mem0 X) :
    BoundGoal kernel Prod L mem0 :=
  terminates_of_count 263
    (fun X hX g hg => (hT X hX).count_le g hg)
    (fun X hX _ _ hb => absurd hb (noTma_of_consistent (by rfl : kernel.NoTma) hX).not_copy)

end
end PTX.Kernels.BlockSum.Proof

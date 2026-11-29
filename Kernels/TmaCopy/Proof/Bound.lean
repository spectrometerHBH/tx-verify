-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmaCopy.Proof.Contracts
import Kernels.TmaCopy.Proof.Protocol.Events
import Lemmas.Kernel.Correct

public section

/-! # Consistent executions have bounded size

Each thread performs at most 10 counted events (`ThreadFacts.count_le`), and the one bulk copy
writes 16 bytes (`bulk_cases`). -/

namespace PTX.Kernels.TmaCopy.Proof
open PTX PTX.Proof

noncomputable section

variable {P : SitePcs} {L : Launch} {A B : Nat} {x : Value} {mem0 : Mem0}

/-- **Consistent executions have bounded size.** -/
theorem bound_goal (_hpre : Pre L A B x mem0)
    (hT : ∀ X, Consistent L kernel [] mem0 X → ThreadFacts P L A B X) :
    BoundGoal kernel [] L mem0 :=
  terminates_of_count 10
    (fun X hX g hg => (hT X hX).count_le g hg)
    (fun X hX _ _ hb => by
      obtain ⟨-, rfl⟩ := bulk_cases (hT X hX) hX hb
      simp [copySpec, bulkSpec])

end

end PTX.Kernels.TmaCopy.Proof

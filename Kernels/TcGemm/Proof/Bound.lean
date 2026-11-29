-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TcGemm.Proof.Contracts
import Kernels.TcGemm.Proof.Protocol.Wit
import Kernels.TcGemm.Proof.Protocol.Events
import Lemmas.Kernel.Correct

public section

/-! # Consistent executions have bounded size

Each thread performs at most 30 counted events (`ThreadFacts.count_le`), and the two bulk copies
write 4096 and 256 bytes (`Wit.bulk`). -/

namespace PTX.Kernels.TcGemm.Proof
open PTX PTX.Proof

noncomputable section

variable {Q : SitePcs} {L : Launch} {A B D : Nat} {a b : Nat → Nat → Int} {mem0 : Mem0}

/-- **Consistent executions have bounded size.** -/
theorem bound_goal (hpre : Pre L A B D a b mem0)
    (hT : ∀ X, Consistent L kernel [] mem0 X → ThreadFacts Q L A B D X) :
    BoundGoal kernel [] L mem0 :=
  terminates_of_count 32
    (fun X hX g hg => (hT X hX).count_le g hg)
    (fun X hX ⟨g, j⟩ s ⟨pc, hb⟩ => by
      obtain ⟨P, m, u, hW⟩ := wit hpre (hT X hX) hX
      obtain ⟨-, -, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := hW.bulk hb <;> simp [specA, specB, bulkSpec])

end

end PTX.Kernels.TcGemm.Proof

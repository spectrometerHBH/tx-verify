-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.RowSum.Proof.Contracts
import Kernels.RowSum.Proof.Top.Values
import Lemmas.V5.SafetyKit

public section

/-! # `row_sum`: safety goal (state-free upper layer via `SafetyKit`) -/

namespace PTX.Kernels.RowSum.Proof
open PTX PTX.V5

noncomputable section

local notation "Prod" => [Assumptions.idealAdd]

variable {L : Launch} {A B M K : Nat} {x : Nat → ℝ} {mem0 : Mem0} {X : Execution}

private theorem access_cases (ht : ThreadFacts L A B M K x X) {i : EvId} {a : Acc} {w : Bool}
    (h : X.Access i a w) :
    (w = false ∧ i.1 < M ∧ i.2 < K ∧ a = accA A K i.1 i.2) ∨
      (w = true ∧ i.1 < M ∧ i.2 = K ∧ a = accB B i.1) := by
  obtain ⟨g, k⟩ := i
  rcases h with ⟨bs, ⟨pc, hr⟩, rfl⟩ | ⟨bs, ⟨pc, hw⟩, rfl⟩ | ⟨old, new, hrmw⟩
  · obtain ⟨h1, h2, rfl⟩ := ht.reads hr; exact .inl ⟨rfl, h1, h2, rfl⟩
  · obtain ⟨h1, h2, rfl, -⟩ := ht.writes hw; exact .inr ⟨rfl, h1, h2, rfl⟩
  · exact absurd hrmw (no_rmw ht)

private theorem no_ub (hpre : Pre L A B M K x mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L A B M K x X) : ¬ HasUb X := by
  rintro ⟨⟨g, k⟩, pc, f, he⟩
  obtain ⟨j, -, pc0, bs, h0, hbad⟩ := ht.ub he
  exact hbad (read_bytes hpre ht hX h0)

private theorem no_unalloc (hpre : Pre L A B M K x mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L A B M K x X) : ¬ Unalloc mem0 X := by
  rintro (⟨e, a, l, htouch, hc, hn⟩ | ⟨e, m, l, hu, hc, hn⟩)
  · obtain ⟨i, -, h⟩ :=
      Execution.NoTma.memTouches_thread (noTma_of_consistent noTma hX) htouch
    obtain ⟨l1, l2, l3⟩ := l
    rcases h with ⟨bs, pc, hr⟩ | ⟨bs, pc, hnc⟩ | ⟨bs, pc, hw⟩ | ⟨old, new, hrmw⟩
    · obtain ⟨hgM, hjK, rfl⟩ := ht.reads hr
      have hrow := row_le hgM (show i.2 + 1 ≤ K by omega)
      simp only [Acc.Covers, Loc.InRange, accA] at hc
      obtain ⟨rfl, rfl, h1, h2⟩ := hc
      have := hpre.input (K * i.1 + i.2) (by omega) (l3 - (A + 4 * (K * i.1 + i.2))) (by omega)
      rw [show A + 4 * (K * i.1 + i.2) + (l3 - (A + 4 * (K * i.1 + i.2))) = l3 by omega, hn] at this
      cases this
    · exact no_nc ht ⟨pc, hnc⟩
    · obtain ⟨hgM, -, rfl, -⟩ := ht.writes hw
      simp only [Acc.Covers, Loc.InRange, accB] at hc
      obtain ⟨rfl, rfl, h1, h2⟩ := hc
      have := hpre.output (l3 - B) (by omega)
      rw [show B + (l3 - B) = l3 by omega] at this
      exact this hn
    · exact absurd hrmw (no_rmw ht)
  · exact absurd hu (noTma_of_consistent noTma hX).not_usesMbar

private theorem no_conflict (hpre : Pre L A B M K x mem0) (hX : Consistent L kernel Prod mem0 X)
    (ht : ThreadFacts L A B M K x X) {e f : AsyncCopy.Ref} {a b : Acc} : ¬ Conflict X e f a b := by
  rintro ⟨hne, we, wf, hae, haf, hw, l, hl1, hl2⟩
  have hn := noTma_of_consistent noTma hX
  obtain ⟨e, rfl, hae⟩ := Execution.NoTma.intent_thread hn hae
  obtain ⟨f, rfl, haf⟩ := Execution.NoTma.intent_thread hn haf
  rcases access_cases ht hae with ⟨rfl, h1, h1', rfl⟩ | ⟨rfl, h1, h1', rfl⟩ <;>
    rcases access_cases ht haf with ⟨rfl, h2, h2', rfl⟩ | ⟨rfl, h2, h2', rfl⟩
  · simp at hw
  · exact covers_A_B hpre h1 h1' h2 hl1 hl2
  · exact covers_A_B hpre h2 h2' h1 hl2 hl1
  · exact hne (congrArg AsyncCopy.Ref.thread (Prod.ext (covers_B_B hl1 hl2) (by omega)))

/-- **No consistent execution is unsafe.** -/
theorem safe_goal (hpre : Pre L A B M K x mem0)
    (hT : ∀ X, Consistent L kernel Prod mem0 X → ThreadFacts L A B M K x X) :
    SafeGoal kernel Prod L mem0 := by
  refine ⟨rfl, fun X hX => ?_⟩
  have ht := hT X hX
  refine plain_not_unsafe_of_flags hX noTma (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_ub hpre hX ht) (no_unalloc hpre hX ht)
    (ConflictsOrdered.of_none fun _ _ _ _ _ hc _ _ _ => no_conflict hpre hX ht hc)
    (by simp [Assumptions.idealAdd, Assumption.idealReal]) fun e a w h hs => ?_
  rcases access_cases ht h with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> simp [accA, accB] at hs

end

end PTX.Kernels.RowSum.Proof

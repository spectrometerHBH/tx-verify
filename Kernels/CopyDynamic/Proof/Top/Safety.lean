-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.CopyDynamic.Proof.Contracts
import Kernels.CopyDynamic.Proof.Top.Values
import Lemmas.V5.SafetyKit

public section

/-! # `copy_dynamic`: safety goal (state-free upper layer) -/

namespace PTX.Kernels.CopyDynamic.Proof
open PTX PTX.V5

noncomputable section

variable {L : Launch} {A B N : Nat} {x : Nat → Value} {mem0 : Mem0} {X : Execution}

private theorem access_cases (ht : ThreadFacts L A B N X) {i : EvId} {a : Acc} {w : Bool}
    (h : X.Access i a w) :
    (w = false ∧ i.1 < N ∧ a = accA A i.1) ∨ (w = true ∧ i.1 < N ∧ i.2 = 1 ∧ a = accB B i.1) := by
  obtain ⟨g, k⟩ := i
  rcases h with ⟨bs, ⟨pc, hr⟩, rfl⟩ | ⟨bs, ⟨pc, hw⟩, rfl⟩ | ⟨old, new, hrmw⟩
  · obtain ⟨-, hgN, rfl⟩ := ht.reads hr; exact .inl ⟨rfl, hgN, rfl⟩
  · obtain ⟨rfl, hgN, rfl, -⟩ := ht.writes hw; exact .inr ⟨rfl, hgN, rfl, rfl⟩
  · exact absurd hrmw (no_rmw ht)

private theorem no_ub (hpre : Pre L A B N x mem0) (hX : Consistent L kernel [] mem0 X)
    (ht : ThreadFacts L A B N X) : ¬ HasUb X := by
  rintro ⟨⟨g, k⟩, pc, f, he⟩
  obtain ⟨-, pc0, rb, h0, hbad⟩ := ht.ub he
  obtain ⟨hv, hb⟩ := read_value hpre hX ht h0
  exact hbad _ hv hb

private theorem no_unalloc (hpre : Pre L A B N x mem0) (hX : Consistent L kernel [] mem0 X)
    (ht : ThreadFacts L A B N X) : ¬ Unalloc mem0 X := by
  rintro (⟨e, a, l, htouch, hc, hn⟩ | ⟨e, m, l, hu, hc, hn⟩)
  · obtain ⟨i, -, h⟩ :=
      Execution.NoTma.memTouches_thread (noTma_of_consistent noTma hX) htouch
    obtain ⟨l1, l2, l3⟩ := l
    rcases h with ⟨bs, pc, hr⟩ | ⟨bs, pc, hnc⟩ | ⟨bs, pc, hw⟩ | ⟨old, new, hrmw⟩
    · obtain ⟨-, hgN, rfl⟩ := ht.reads hr
      simp only [Acc.Covers, Loc.InRange, accA] at hc
      obtain ⟨rfl, rfl, h1, h2⟩ := hc
      have := hpre.input i.1 hgN (l3 - (A + 4 * i.1)) (by omega)
      rw [show A + 4 * i.1 + (l3 - (A + 4 * i.1)) = l3 by omega, hn] at this; cases this
    · rcases ht.kinds hnc with ⟨_, _, h⟩ | ⟨_, _, h⟩ | h | ⟨_, h⟩ <;> simp at h
    · obtain ⟨-, hgN, rfl, -⟩ := ht.writes hw
      simp only [Acc.Covers, Loc.InRange, accB] at hc
      obtain ⟨rfl, rfl, h1, h2⟩ := hc
      have := hpre.output (l3 - B) (by omega)
      rw [show B + (l3 - B) = l3 by omega] at this; exact this hn
    · exact absurd hrmw (no_rmw ht)
  · exact absurd hu (noTma_of_consistent noTma hX).not_usesMbar

private theorem ordered (hpre : Pre L A B N x mem0) (hX : Consistent L kernel [] mem0 X)
    (ht : ThreadFacts L A B N X) : ConflictsOrdered L X fun _ => True := by
  refine ConflictsOrdered.of_none fun e f a b l hc h1 h2 _ => ?_
  obtain ⟨hne, we, wf, hae, haf, hw, -⟩ := hc
  have hn := noTma_of_consistent noTma hX
  obtain ⟨e, rfl, hae⟩ := Execution.NoTma.intent_thread hn hae
  obtain ⟨f, rfl, haf⟩ := Execution.NoTma.intent_thread hn haf
  rcases access_cases ht hae with ⟨rfl, he, rfl⟩ | ⟨rfl, he, he1, rfl⟩ <;>
    rcases access_cases ht haf with ⟨rfl, hf, rfl⟩ | ⟨rfl, hf, hf1, rfl⟩
  · simp at hw
  · exact covers_A_B hpre he hf h1 h2
  · exact covers_A_B hpre hf he h2 h1
  · exact hne (congrArg AsyncCopy.Ref.thread (Prod.ext (covers_B_B h1 h2) (by omega)))

/-- **No consistent execution is unsafe.** -/
theorem safe_goal (hpre : Pre L A B N x mem0)
    (hT : ∀ X, Consistent L kernel [] mem0 X → ThreadFacts L A B N X) :
    SafeGoal kernel [] L mem0 := by
  refine ⟨rfl, fun X hX => ?_⟩
  have ht := hT X hX
  refine plain_not_unsafe_of_flags hX noTma (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_ub hpre hX ht) (no_unalloc hpre hX ht) (ordered hpre hX ht) (by simp) fun e a w h hs => ?_
  rcases access_cases ht h with ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> simp [accA, accB] at hs

end

end PTX.Kernels.CopyDynamic.Proof

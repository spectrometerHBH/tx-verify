-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.AddOne.Proof.Contracts
import Kernels.AddOne.Proof.Top.Values
import Lemmas.V5.SafetyKit
import Lemmas.Kernel.Frame

public section

/-! # `add_one`: safety goal (state-free upper layer via `SafetyKit`) -/

namespace PTX.Kernels.AddOne.Proof
open PTX PTX.V5

noncomputable section

variable {L : Launch} {A : Nat} {x : Nat → BitVec 32} {mem0 : Mem0} {X : Execution}

private theorem access_cases (ht : ThreadFacts L A X) {i : EvId} {a : Acc} {w : Bool}
    (h : X.Access i a w) :
    (w = false ∧ i.2 = 0 ∧ a = accA A i.1) ∨ (w = true ∧ i.2 = 1 ∧ a = accA A i.1) := by
  obtain ⟨g, k⟩ := i
  rcases h with ⟨bs, ⟨pc, hr⟩, rfl⟩ | ⟨bs, ⟨pc, hw⟩, rfl⟩ | ⟨old, new, hrmw⟩
  · obtain ⟨rfl, rfl⟩ := ht.reads hr; exact .inl ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl, -⟩ := ht.writes hw; exact .inr ⟨rfl, rfl, rfl⟩
  · exact absurd hrmw (no_rmw ht)

private theorem no_ub (hpre : Pre L A x mem0) (hX : Consistent L kernel [] mem0 X)
    (ht : ThreadFacts L A X) : ¬ HasUb X := by
  rintro ⟨⟨g, k⟩, pc, f, he⟩
  obtain ⟨pc0, rb, h0, hbad⟩ := ht.ub he
  exact hbad (x g) (read_value hpre hX ht h0)

private theorem no_unalloc (hpre : Pre L A x mem0) (hX : Consistent L kernel [] mem0 X)
    (ht : ThreadFacts L A X) : ¬ Unalloc mem0 X := by
  rintro (⟨e, a, l, htouch, hc, hn⟩ | ⟨e, m, l, hu, hc, hn⟩)
  · obtain ⟨i, -, h⟩ :=
      Execution.NoTma.memTouches_thread (noTma_of_consistent noTma hX) htouch
    obtain ⟨l1, l2, l3⟩ := l
    have hacc : ∀ {pc kd}, X.get i = some ⟨pc, kd⟩ → a = accA A i.1 → False := by
      intro pc kd hget ha; subst ha
      have hgB := lt_block hpre (Frame.lt_of_get hX hget)
      simp only [Acc.Covers, Loc.InRange, accA] at hc
      obtain ⟨rfl, rfl, h1, h2⟩ := hc
      have := hpre.input i.1 hgB (l3 - (A + 4 * i.1)) (by omega)
      rw [show A + 4 * i.1 + (l3 - (A + 4 * i.1)) = l3 by omega, hn] at this
      cases this
    rcases h with ⟨bs, pc, hr⟩ | ⟨bs, pc, hnc⟩ | ⟨bs, pc, hw⟩ | ⟨old, new, hrmw⟩
    · exact hacc hr (ht.reads hr).2
    · rcases ht.kinds hnc with ⟨_, _, h⟩ | ⟨_, _, h⟩ | h | ⟨_, h⟩ <;> simp at h
    · exact hacc hw (ht.writes hw).2.1
    · exact absurd hrmw (no_rmw ht)
  · exact absurd hu (noTma_of_consistent noTma hX).not_usesMbar

private theorem ordered (ht : ThreadFacts L A X) (hX : Consistent L kernel [] mem0 X) :
    ConflictsOrdered L X fun _ => True := by
  intro e f a b l hc h1 h2 _
  obtain ⟨hne, we, wf, hae, haf, hw, -⟩ := hc
  have hn := noTma_of_consistent noTma hX
  obtain ⟨⟨g, k⟩, rfl, hae⟩ := Execution.NoTma.intent_thread hn hae
  obtain ⟨⟨h, k'⟩, rfl, haf⟩ := Execution.NoTma.intent_thread hn haf
  have hacc := fun {i a w} (hi : X.Access i a w) => access_cases ht hi
  rcases hacc hae with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hacc haf with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    obtain rfl := covers_A_A h1 h2
  · simp at hw
  · rcases haf with ⟨_, -, hb⟩ | ⟨bs, ⟨pc, h1'⟩, -⟩ | ⟨old, new, hrmw⟩
    · cases hb
    · obtain ⟨-, ha, _, _, h0, -⟩ := ht.writes h1'
      exact .inl (read_before_write h0 h1' ha l)
    · exact absurd hrmw (no_rmw ht)
  · rcases hae with ⟨_, -, hb⟩ | ⟨bs, ⟨pc, h1'⟩, -⟩ | ⟨old, new, hrmw⟩
    · cases hb
    · obtain ⟨-, ha, _, _, h0, -⟩ := ht.writes h1'
      exact .inr (read_before_write h0 h1' ha l)
    · exact absurd hrmw (no_rmw ht)
  · exact absurd rfl hne

/-- **No consistent execution is unsafe.** -/
theorem safe_goal (hpre : Pre L A x mem0)
    (hT : ∀ X, Consistent L kernel [] mem0 X → ThreadFacts L A X) :
    SafeGoal kernel [] L mem0 := by
  refine ⟨rfl, fun X hX => ?_⟩
  have ht := hT X hX
  refine plain_not_unsafe_of_flags hX noTma (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_ub hpre hX ht) (no_unalloc hpre hX ht) (ordered ht hX) (by simp) fun e a w h hs => ?_
  rcases access_cases ht h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp [accA] at hs

end

end PTX.Kernels.AddOne.Proof

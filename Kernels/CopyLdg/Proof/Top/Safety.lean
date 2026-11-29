-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.CopyLdg.Proof.Contracts
import Kernels.CopyLdg.Proof.Top.Values
import Lemmas.V5.SafetyKit

public section

/-! # `copy_ldg`: safety goal (state-free upper layer) -/

namespace PTX.Kernels.CopyLdg.Proof
open PTX PTX.V5

local notation "Nc" => [Assumptions.ncInput]

noncomputable section

variable {L : Launch} {A B N : Nat} {x : Nat → Value} {mem0 : Mem0} {X : Execution}

private theorem access_write (ht : ThreadFacts L A B N X) {i : EvId} {a : Acc} {w : Bool}
    (h : X.Access i a w) : i.1 < N ∧ i.2 = 1 ∧ a = accB B i.1 := by
  obtain ⟨g, k⟩ := i
  rcases h with ⟨bs, hr, -⟩ | ⟨bs, ⟨pc, hw⟩, -⟩ | ⟨old, new, hrmw⟩
  · exact absurd hr (no_rd ht)
  · obtain ⟨rfl, hgN, rfl, -⟩ := ht.writes hw; exact ⟨hgN, rfl, rfl⟩
  · exact absurd hrmw (no_rmw ht)

private theorem no_ub (hpre : Pre L A B N x mem0) (hX : Consistent L kernel Nc mem0 X)
    (ht : ThreadFacts L A B N X) : ¬ HasUb X := by
  rintro ⟨⟨g, k⟩, pc, f, he⟩
  obtain ⟨-, pc0, rb, h0, hbad⟩ := ht.ub he
  obtain ⟨hv, hb⟩ := read_value hpre hX ht h0
  exact hbad _ hv hb

private theorem no_unalloc (hpre : Pre L A B N x mem0) (hX : Consistent L kernel Nc mem0 X)
    (ht : ThreadFacts L A B N X) : ¬ Unalloc mem0 X := by
  rintro (⟨e, a, l, htouch, hc, hn⟩ | ⟨e, m, l, hu, hc, hn⟩)
  · obtain ⟨i, -, h⟩ :=
      Execution.NoTma.memTouches_thread (noTma_of_consistent noTma hX) htouch
    obtain ⟨l1, l2, l3⟩ := l
    rcases h with ⟨bs, pc, hr⟩ | ⟨bs, pc, hnc⟩ | ⟨bs, pc, hw⟩ | ⟨old, new, hrmw⟩
    · exact absurd ⟨pc, hr⟩ (no_rd ht)
    · obtain ⟨-, -, hgN, rfl⟩ := ht.ncreads hnc
      simp only [Acc.Covers, Loc.InRange, accA] at hc
      obtain ⟨rfl, rfl, h1, h2⟩ := hc
      have := hpre.input i.1 hgN (l3 - (A + 4 * i.1)) (by omega)
      rw [show A + 4 * i.1 + (l3 - (A + 4 * i.1)) = l3 by omega, hn] at this; cases this
    · obtain ⟨-, hgN, rfl, -⟩ := ht.writes hw
      simp only [Acc.Covers, Loc.InRange, accB] at hc
      obtain ⟨rfl, rfl, h1, h2⟩ := hc
      have := hpre.output (l3 - B) (by omega)
      rw [show B + (l3 - B) = l3 by omega] at this; exact this hn
    · exact absurd hrmw (no_rmw ht)
  · exact absurd hu (noTma_of_consistent noTma hX).not_usesMbar

private theorem ordered (hX : Consistent L kernel Nc mem0 X)
    (ht : ThreadFacts L A B N X) : ConflictsOrdered L X fun _ => True := by
  refine ConflictsOrdered.of_none fun e f a b l hc h1 h2 _ => ?_
  obtain ⟨hne, we, wf, hae, haf, -, -⟩ := hc
  have hn := noTma_of_consistent noTma hX
  obtain ⟨e, rfl, hae⟩ := Execution.NoTma.intent_thread hn hae
  obtain ⟨f, rfl, haf⟩ := Execution.NoTma.intent_thread hn haf
  obtain ⟨-, he1, rfl⟩ := access_write ht hae
  obtain ⟨-, hf1, rfl⟩ := access_write ht haf
  exact hne (congrArg AsyncCopy.Ref.thread (Prod.ext (covers_B_B h1 h2) (by omega)))

/-- **No consistent execution is unsafe.** -/
theorem safe_goal (hpre : Pre L A B N x mem0)
    (hT : ∀ X, Consistent L kernel Nc mem0 X → ThreadFacts L A B N X) :
    SafeGoal kernel Nc L mem0 := by
  refine ⟨rfl, fun X hX => ?_⟩
  have ht := hT X hX
  have hn := noTma_of_consistent noTma hX
  refine plain_not_unsafe_of_flags hX noTma (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_ub hpre hX ht) (no_unalloc hpre hX ht) (ordered hX ht) ?_ fun e a w h hs => ?_
  · rintro ⟨a, ha, hub⟩
    simp only [List.mem_singleton] at ha; subst ha
    obtain ⟨e, pc, a, bs, w, a', l, hnc, -, hc1, hw, hc2⟩ := hub
    obtain ⟨w, rfl, hwThread⟩ := Execution.NoTma.intent_thread hn hw
    obtain ⟨-, -, hgN, rfl⟩ := ht.ncreads hnc
    obtain ⟨hwN, -, rfl⟩ := access_write ht hwThread
    exact covers_A_B hpre hgN hwN hc1 hc2
  · obtain ⟨-, -, rfl⟩ := access_write ht h
    simp [accB] at hs

end

end PTX.Kernels.CopyLdg.Proof

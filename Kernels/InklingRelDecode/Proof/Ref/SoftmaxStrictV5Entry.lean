-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Typed

/-! ## Ref.SoftmaxStrictV5Entry -/

section

public section

/-! # The typed invariant at the entry of the softmax's strict window (pure V5)

At pc 574, the first position of the window, the table names the predicates 3 and 177, the
16-bit word 199, the 32-bit words `entryWords`, the 64-bit words 2019, 2023 and 2024 (2019 an
even one), and no shape (`entryTag`, `tag_574`, `even_574`, `sh_574`, by kernel decision over
the table's registers). `EntryTags L t` is what the window needs of the registers there, with
the scale parameter in register 525; `entry_inv`: a state at pc 574 at no sub-step, with no
pending access and no fault, whose registers satisfy `EntryTags`, satisfies `Inv`. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX PTX.V5.Core PTX.V5.Cert

noncomputable section

/-- The 32-bit words of the window's entry. -/
@[expose] def entryWords : List Nat :=
  [462, 463, 464, 478, 481, 482, 483, 484, 485, 486, 487, 490, 491, 525, 527, 532, 533, 610,
    666, 792, 1912]

/-- The tags of the table at pc 574. -/
@[expose] def entryTag (r : Nat) : Option VTag :=
  if r ∈ [3, 177] then some .pred
  else if r = 199 then some (.bits 16)
  else if r ∈ entryWords then some (.bits 32)
  else if r ∈ [2019, 2023, 2024] then some (.bits 64)
  else none

theorem tag_574_list : ∀ r ∈ regList, tagAt r 574 = entryTag r := by decide +kernel

theorem even_574_list : ∀ r ∈ regList, evenAt r 574 = (r == 2019) := by decide +kernel

theorem sh_574_list : ∀ r ∈ shRegList, shAt r 574 = none := by decide +kernel

/-- The tag of a register at pc 574 is its `entryTag`. -/
theorem tag_574 {r : Nat} {tg : VTag} (h : tagAt r 574 = some tg) : entryTag r = some tg := by
  rw [← tag_574_list r (mem_regList (Or.inl (by rw [h]; simp)))]; exact h

/-- The only even word at pc 574 is register 2019. -/
theorem even_574 {r : Nat} (h : evenAt r 574 = true) : r = 2019 := by
  have := even_574_list r (mem_regList (Or.inr h))
  rw [h] at this
  exact (beq_iff_eq.mp this.symm)

/-- No register has a shape at pc 574. -/
theorem sh_574 (r : Nat) : shAt r 574 = none := by
  by_cases h : shAt r 574 = none
  · exact h
  · exact sh_574_list r (mem_shRegList h)

/-- **What the window needs of the registers at its entry.** -/
structure EntryTags (L : Launch) (t : TState) : Prop where
  pred : ∀ r ∈ [3, 177], ∃ b, t.regs r = some (.pred b)
  half : ∃ x, t.regs 199 = some (.bits 16 x)
  word : ∀ r ∈ entryWords, ∃ x, t.regs r = some (.bits 32 x)
  wide : ∀ r ∈ [2019, 2023, 2024], ∃ x, t.regs r = some (.bits 64 x)
  even : ∃ x : BitVec 64, t.regs 2019 = some (.bits 64 x) ∧ x.toNat % 2 = 0
  scale : t.regs 525 = some (Softmax.Data.scaleVal L)

theorem tabOk_entry {L : Launch} {t : TState} (h : EntryTags L t) : TabOk 574 t := by
  intro r tg ht
  have he := tag_574 ht
  unfold entryTag at he
  split_ifs at he with h1 h2 h3 h4 <;> cases he
  · obtain ⟨b, hb⟩ := h.pred r h1; exact ⟨_, hb, b, rfl⟩
  · subst h2; obtain ⟨x, hx⟩ := h.half; exact ⟨_, hx, x, rfl⟩
  · obtain ⟨x, hx⟩ := h.word r h3; exact ⟨_, hx, x, rfl⟩
  · obtain ⟨x, hx⟩ := h.wide r h4; exact ⟨_, hx, x, rfl⟩

/-- **The typed invariant at the window's entry.** -/
theorem entry_inv {L : Launch} {t : TState} (hpc : t.pc = 574) (hf : t.fault = none)
    (hs : t.sub = 0) (ha : t.acc = []) (h : EntryTags L t) : Inv L t := by
  refine ⟨by rw [hpc]; decide, hf, hs, ha, hpc ▸ tabOk_entry h, ?_, ⟨h.scale, ?_⟩, ?_⟩
  · intro r hr
    rw [hpc] at hr
    rw [even_574 hr]
    exact h.even
  · intro h600; rw [hpc] at h600; cases h600
  · intro r k hk
    rw [hpc, sh_574] at hk
    cases hk

/-- A 32-bit word `b32 n` is a 32-bit word. -/
theorem bits32_of_b32 {t : TState} {r n : Nat} (h : t.regs r = some (b32 n)) :
    ∃ x, t.regs r = some (.bits 32 x) := ⟨_, h⟩

end

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

end
end

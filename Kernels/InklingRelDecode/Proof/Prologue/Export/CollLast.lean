-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Export.WarpRel
public import Kernels.InklingRelDecode.Proof.Common.Follow
public import Kernels.InklingRelDecode.Proof.Lib.Block
import Kernels.InklingRelDecode.Proof.Common.RoleView.Prologue

public section

/-! # What follows a blocking event of the prologue

A blocking event of the prologue is followed by a state at no collective, except the five
barriers of each preload block, whose successors are the block's shuffle and elections. The
machine does not stop after them. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Prologue.Export
open PTX PTX.Flow PTX.Frame

private theorem blk_sites : ∀ s : Prologue.Site, s ≠ .exit → s.pc ∈ Lib.blockPcs →
    s = .sMax ∨ s = .bar2 ∨ (∃ b j, s = .pb b j) ∨ s = .bar18 := by
  intro s
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem query_site (tid : Nat) (d : Prologue.Control.D) (n : Nat) :
    isWarpAt (Prologue.Control.querySite tid d n).pc = false := by
  unfold Prologue.Control.querySite
  repeat' split
  all_goals decide +kernel

private theorem next_block {Q L g} (d : Prologue.Control.D) (e : Event) (hx : d.site ≠ .exit)
    (hb : d.site.pc ∈ Lib.blockPcs) :
    ∃ d', Prologue.Control.next Q L g d e = some (some d') ∧
      (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs) := by
  rcases blk_sites _ hx hb with h | h | ⟨b, j, h⟩ | h <;> simp only [h, Prologue.Control.next]
  · exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩
  · split
    · exact ⟨_, rfl, fun h => absurd h (by simp [query_site])⟩
    · exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩
  · fin_cases b <;> fin_cases j <;> dsimp only
    all_goals first
      | exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩
      | (split <;> exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩)
  · exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩

public theorem block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 27 ≤ e.pc ∧ e.pc < 574) (hb : e.pc ∈ Lib.blockPcs) :
    Lib.BlockFacts (schedule Q L).code (CollAt Q L) X g k e :=
  Common.RoleView.prologue_block hp hX hf he hu nu hr hb
    (fun d hx hpc => next_block d e hx (hpc ▸ hb))

end PTX.Kernels.InklingRelDecode.Proof.Prologue.Export

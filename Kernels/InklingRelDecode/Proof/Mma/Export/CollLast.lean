-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Export.WarpRel
public import Kernels.InklingRelDecode.Proof.Common.Follow
public import Kernels.InklingRelDecode.Proof.Lib.Block
import Kernels.InklingRelDecode.Proof.Common.RoleView.Mma

public section

/-! # What follows a blocking event of the MMA warp

A blocking event of the MMA warp is followed by a state at no collective. The machine does not
stop after it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Mma.Export
open PTX PTX.Flow PTX.Frame

private theorem blk_sites : ∀ s : Mma.Site, s ≠ .dispatch → s.pc ∈ Lib.blockPcs →
    s = .setMaxReg ∨ s = .bar0 ∨ s = .bar1 ∨ s = .setMaxRegInc := by
  intro s
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem next_block {L g} (d : Mma.D) (e : Event) (hx : d.site ≠ .dispatch)
    (hb : d.site.pc ∈ Lib.blockPcs) :
    ∃ d', Mma.next L g d e = some (some d') ∧
      (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs) := by
  rcases blk_sites _ hx hb with h | h | h | h <;> simp only [Mma.next, h]
  all_goals first
    | exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩
    | (try simp only [Mma.startSite]
       repeat' split
       all_goals exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩)

public theorem block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 2422 ≤ e.pc ∧ e.pc < 2557) (hb : e.pc ∈ Lib.blockPcs) :
    Lib.BlockFacts (schedule Q L).code (CollAt Q L) X g k e :=
  Common.RoleView.mma_block hp hX hf he hu nu hr hb
    (fun d hx hpc => next_block d e hx (hpc ▸ hb))

end PTX.Kernels.InklingRelDecode.Proof.Mma.Export

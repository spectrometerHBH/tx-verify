-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Export.WarpRel
public import Kernels.InklingRelDecode.Proof.Common.Follow
public import Kernels.InklingRelDecode.Proof.Lib.Block
import Kernels.InklingRelDecode.Proof.Common.RoleView.Epilogue

public section

/-! # What follows a blocking event of the epilogue

A blocking event of the epilogue is followed by a state at no collective. The machine does not
stop after it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export
open PTX PTX.Flow PTX.Frame

private theorem blk_sites : ∀ s : Epilogue.Site, s.pc ∈ Lib.blockPcs →
    s = .load ∨ s = .waitLd ∨ s = .join ∨ s = .setMax ∨ s = .sync1 ∨ s = .sync0 ∨ s = .dealloc := by
  intro s
  cases s <;> repeat' first | decide +kernel | (rename_i j; revert j)

private theorem next_block {ent : Epilogue.Control.Entry} {L g} (d : Epilogue.Control.D)
    (ev : Event)
    (hb : d.site.pc ∈ Lib.blockPcs) :
    ∃ d', Epilogue.Control.next ent L g d ev = some (some d') ∧
      (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs) := by
  rcases blk_sites _ hb with h | h | h | h | h | h | h <;> simp only [Epilogue.Control.next, h]
  all_goals first
    | exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩
    | (try simp only [Epilogue.Control.firstStore]
       repeat' split
       all_goals exact ⟨_, rfl, by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩)

public theorem block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 2565 ≤ e.pc ∧ e.pc < 2853) (hb : e.pc ∈ Lib.blockPcs) :
    Lib.BlockFacts (schedule Q L).code (CollAt Q L) X g k e :=
  Common.RoleView.epilogue_block hp hX hf he hu nu hr hb
    (fun ent d hpc => next_block (ent := ent) d e (hpc ▸ hb))

end PTX.Kernels.InklingRelDecode.Proof.Epilogue.Export

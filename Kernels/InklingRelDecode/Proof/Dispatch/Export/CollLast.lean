-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Export.WarpRel
public import Kernels.InklingRelDecode.Proof.Common.Follow
public import Kernels.InklingRelDecode.Proof.Lib.Block
import Kernels.InklingRelDecode.Proof.Common.RoleView.Dispatch

public section

/-! # What follows a blocking event of the dispatch loop

A blocking event of the dispatch loop (the rendezvous of the idle rounds and of the exit) is
followed by a state at no collective. The machine does not stop after it. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Dispatch.Export
open PTX PTX.Flow PTX.Frame

private theorem blk_sites : ∀ s : Dispatch.Site, s ≠ .loaderEntry → s ≠ .mmaEntry →
    s.pc ∈ Lib.blockPcs → s = .idleDec ∨ s = .idleSync ∨ s = .idleSyncAgain ∨ s = .idleInc ∨
      s = .head ∨ s = .sync ∨ s = .badSync ∨ s = .badSyncAgain ∨ s = .exitSync ∨
      s = .exitDealloc := by
  intro s
  cases s <;> decide +kernel

private theorem next_block {L g} (d : Dispatch.D) (e : Event) (h1 : d.site ≠ .loaderEntry)
    (h2 : d.site ≠ .mmaEntry) (hb : d.site.pc ∈ Lib.blockPcs) :
    ∃ d', Dispatch.next L g d e = some (some d') ∧
      d'.site ≠ .loaderEntry ∧ d'.site ≠ .mmaEntry ∧
      (isWarpAt d'.site.pc = true → (d.site.pc, d'.site.pc) ∈ Lib.pairs) := by
  rcases blk_sites _ h1 h2 hb with h | h | h | h | h | h | h | h | h | h <;>
    simp only [Dispatch.next, h]
  all_goals first
    | exact ⟨_, rfl, nofun, nofun,
        by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩
    | (repeat' split
       all_goals exact ⟨_, rfl, nofun, nofun,
         by intro h; dsimp only at h ⊢; revert h; decide +kernel⟩)

public theorem block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : 2333 ≤ e.pc ∧ e.pc ≤ 2338 ∨ e.pc = 2557 ∨ e.pc = 2558 ∨ 2853 ≤ e.pc ∧ e.pc ≤ 2854)
    (hb : e.pc ∈ Lib.blockPcs) :
    Lib.BlockFacts (schedule Q L).code (CollAt Q L) X g k e :=
  Common.RoleView.dispatch_block hp hX hf he hu nu hr hb
    (fun d h1 h2 hpc => next_block d e h1 h2 (hpc ▸ hb))

end PTX.Kernels.InklingRelDecode.Proof.Dispatch.Export

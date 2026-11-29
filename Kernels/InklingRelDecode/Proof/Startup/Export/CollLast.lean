-- SPDX-License-Identifier: Apache-2.0
-- domain: consistent
module

public import Kernels.InklingRelDecode.Proof.Common.Export.WarpRel
public import Kernels.InklingRelDecode.Proof.Common.Follow
public import Kernels.InklingRelDecode.Proof.Lib.Block
import Kernels.InklingRelDecode.Proof.Common.RoleView.Startup

public section

/-! # What follows a blocking event of the startup

A blocking event of the startup is followed by a state at no collective, except the barrier at
pc 14 and the relinquish at pc 15, which precede the shuffle at pc 17. The machine does not stop
after them. -/

namespace PTX.Kernels.InklingRelDecode.Proof.Startup.Export
open PTX PTX.Flow PTX.Frame

private theorem succ_block {L g} (s : Startup.D) (e : Event) (hne : ∀ r, s.site ≠ .enter r)
    (hb : s.site.pc ∈ Lib.blockPcs) :
    ∃ s', Startup.succ L g s e = some (some s') ∧ (∀ r, s'.site ≠ .enter r) ∧
      (isWarpAt s'.site.pc = true → (s.site.pc, s'.site.pc) ∈ Lib.pairs) := by
  obtain ⟨site, tm, x, w⟩ := s
  cases site <;> simp only [Startup.Site.pc] at hb
  case ld0 | shfl => exact absurd hb (by decide)
  case enter r => exact absurd rfl (hne r)
  all_goals simp only [Startup.succ]
  case alloc =>
    split
    all_goals exact ⟨_, rfl, nofun, fun h =>
      absurd h (by simp only [Startup.Site.pc]; decide +kernel)⟩
  case allocWr | bar0 =>
    exact ⟨_, rfl, nofun, fun h => absurd h (by simp only [Startup.Site.pc]; decide +kernel)⟩
  case bar1 =>
    split
    · exact ⟨_, rfl, nofun, fun h => absurd h (by simp only [Startup.Site.pc]; decide +kernel)⟩
    · exact ⟨_, rfl, nofun, fun _ => by simp only [Startup.Site.pc]; decide⟩
  case relinq => exact ⟨_, rfl, nofun, fun _ => by simp only [Startup.Site.pc]; decide⟩

public theorem block {Q L m X g k e} (hp : Pre Q L m)
    (hX : Consistent L kernel Assumptions.all m X) (hf : Follow Q L X)
    (he : X.get (g, k) = some e) (hu : ∀ f, e.kind ≠ .ub f) (nu : NoUbBefore X g k)
    (hr : e.pc < 27) (hb : e.pc ∈ Lib.blockPcs) :
    Lib.BlockFacts (schedule Q L).code (CollAt Q L) X g k e :=
  Common.RoleView.startup_block hp hX hf he hu nu hr hb
    (fun s hne hpc => succ_block s e hne (hpc ▸ hb))

/-- A lane at the startup shuffle has made both startup rendezvous. -/
public theorem bars_shfl {Q L m X z} (hp : Pre Q L m) (hX : Consistent L kernel Assumptions.all m X)
    (nu : NoUbBefore X z (X.tr z).length)
    (hat : Lib.StateAt (schedule Q L).code X z (X.tr z).length fun σ =>
      ((schedule Q L).code z).pc σ = 17) : (X.tr z).countP (Execution.isBarId 0) = 2 :=
  Common.RoleView.startup_bars_shfl hp hX nu hat

end PTX.Kernels.InklingRelDecode.Proof.Startup.Export

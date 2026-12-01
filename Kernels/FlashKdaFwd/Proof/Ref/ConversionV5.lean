-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.Chain
import Kernels.FlashKdaFwd.Proof.Cert.Shard1
import Lemmas.V5.Step.Combinators
import Tactics.KernelRfl

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion
open PTX PTX.Kernels.FlashKdaFwd.Proof.Thread

noncomputable section

private theorem barrier_live : live Shard1.pc_bar_4 = live Shard1.pc_bar_3 := by
  kernel_rfl

private theorem barrier_facts (w : Nat → BitVec 64) (p : Nat → Bool) (x : Nat → Value) :
    facts ⟨.bar 4, w, p, x⟩ = facts ⟨.bar 3, w, p, x⟩ :=
  congrArg (fun regs => regs.map fun r => (r, valueOf ⟨.bar 4, w, p, x⟩ r)) barrier_live

/-- The first conversion barrier advances to the second with the same registers. -/
theorem barrier_step (L : Launch) (g : Nat) (d0 : D) (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) :
    (siteMachine (codeFrom L g d0)).StepAt ⟨.bar 3, w, p, x⟩ := by
  refine V5.Step.stepAt_advance (C := siteMachine (codeFrom L g d0))
    (path := []) (d' := ⟨.bar 4, w, p, x⟩) Shard1.code_bar_3 rfl trivial rfl ?_ ?_
  · intros
    rfl
  · intro t e hat _ _
    obtain ⟨hpc, hsub, hacc, hfault, hregs⟩ := hat
    refine ⟨rfl, PTX.next t, rfl, ⟨?_, hsub, hacc, hfault, ?_⟩, trivial⟩
    · exact congrArg (· + 1) hpc
    · change PTX.Proof.Holds t.regs (facts ⟨.bar 4, w, p, x⟩)
      rw [barrier_facts]
      exact hregs

end
end PTX.Kernels.FlashKdaFwd.Proof.Ref.Conversion

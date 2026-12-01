-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.Chain
import Kernels.FlashKdaFwd.Proof.Cert.Shard2
import Kernels.FlashKdaFwd.Proof.Cert.Shard3
import Kernels.FlashKdaFwd.Proof.Cert.Shard4
import Kernels.FlashKdaFwd.Proof.Cert.Shard5
import Kernels.FlashKdaFwd.Proof.Cert.Shard6
import Lemmas.V5.Step.Combinators

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Ref
open PTX PTX.Kernels.FlashKdaFwd.Proof.Thread

/-- Every trap site terminates with a fault and has no continuing event. -/
theorem trap_step (L : Launch) (g : Nat) (d0 : D) (w : Nat → BitVec 64)
    (p : Nat → Bool) (x : Nat → Value) (j : Fin 14) :
    (siteMachine (codeFrom L g d0)).StepAt ⟨.trap j, w, p, x⟩ := by
  fin_cases j
  · exact V5.Step.stepAt_trap (C := siteMachine (codeFrom L g d0))
      Shard2.code_trap_0 rfl trivial
  · exact V5.Step.stepAt_trap (C := siteMachine (codeFrom L g d0))
      Shard2.code_trap_1 rfl trivial
  · exact V5.Step.stepAt_trap (C := siteMachine (codeFrom L g d0))
      Shard3.code_trap_2 rfl trivial
  · exact V5.Step.stepAt_trap (C := siteMachine (codeFrom L g d0))
      Shard3.code_trap_3 rfl trivial
  · exact V5.Step.stepAt_trap (C := siteMachine (codeFrom L g d0))
      Shard3.code_trap_4 rfl trivial
  · exact V5.Step.stepAt_trap (C := siteMachine (codeFrom L g d0))
      Shard3.code_trap_5 rfl trivial
  · exact V5.Step.stepAt_trap (C := siteMachine (codeFrom L g d0))
      Shard4.code_trap_6 rfl trivial
  · exact V5.Step.stepAt_trap (C := siteMachine (codeFrom L g d0))
      Shard4.code_trap_7 rfl trivial
  · exact V5.Step.stepAt_trap (C := siteMachine (codeFrom L g d0))
      Shard4.code_trap_8 rfl trivial
  · exact V5.Step.stepAt_trap (C := siteMachine (codeFrom L g d0))
      Shard5.code_trap_9 rfl trivial
  · exact V5.Step.stepAt_trap (C := siteMachine (codeFrom L g d0))
      Shard5.code_trap_10 rfl trivial
  · exact V5.Step.stepAt_trap (C := siteMachine (codeFrom L g d0))
      Shard5.code_trap_11 rfl trivial
  · exact V5.Step.stepAt_trap (C := siteMachine (codeFrom L g d0))
      Shard5.code_trap_12 rfl trivial
  · exact V5.Step.stepAt_trap (C := siteMachine (codeFrom L g d0))
      Shard6.code_trap_13 rfl trivial

end PTX.Kernels.FlashKdaFwd.Proof.Ref

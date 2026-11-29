-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Softmax.Data
import Kernels.TmlFa4Fwd.Proof.Cert.Code6
import Kernels.TmlFa4Fwd.Proof.Cert.Code7
import Kernels.TmlFa4Fwd.Proof.Cert.Code8
import Kernels.TmlFa4Fwd.Proof.Cert.Code9
import Kernels.TmlFa4Fwd.Proof.Cert.Code10
import Kernels.TmlFa4Fwd.Proof.Cert.Code11
import Kernels.TmlFa4Fwd.Proof.Cert.Code12
import Kernels.TmlFa4Fwd.Proof.Cert.Code13
import Kernels.TmlFa4Fwd.Proof.Cert.Code14
import Kernels.TmlFa4Fwd.Proof.Cert.Code15
import Kernels.TmlFa4Fwd.Proof.Cert.Code17
import Kernels.TmlFa4Fwd.Proof.Softmax.Base
import Kernels.TmlFa4Fwd.Proof.Softmax.BiasUnpack
import Kernels.TmlFa4Fwd.Proof.Softmax.StepsBiasLoadProof
import Std.Tactic.BVDecide.Normalize.Prop

public section

/-! # Final elements of first bias loads 12 to 15 -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX PTX.Proof PTX.Flow

noncomputable section
set_option maxRecDepth 100000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : Params} {L : Launch} {m : Mem0} {g : Nat}

private theorem stepAt_bld3_first_12 (hp : Pre p L m) (v : V) (a0 a1 a2 : Value) :
    (codeD p L g).StepAt ⟨.bld false 12, v, 3, [a0, a1, a2]⟩ := by
  have hparams := params hp
  soft_bld3

private theorem stepAt_bld3_first_13 (hp : Pre p L m) (v : V) (a0 a1 a2 : Value) :
    (codeD p L g).StepAt ⟨.bld false 13, v, 3, [a0, a1, a2]⟩ := by
  have hparams := params hp
  soft_bld3

private theorem stepAt_bld3_first_14 (hp : Pre p L m) (v : V) (a0 a1 a2 : Value) :
    (codeD p L g).StepAt ⟨.bld false 14, v, 3, [a0, a1, a2]⟩ := by
  have hparams := params hp
  soft_bld3

private theorem stepAt_bld3_first_15 (hp : Pre p L m) (v : V) (a0 a1 a2 : Value) :
    (codeD p L g).StepAt ⟨.bld false 15, v, 3, [a0, a1, a2]⟩ := by
  have hparams := params hp
  soft_bld3

theorem stepAt_bld3_first_12to15 (hp : Pre p L m) (c : Fin 16) (v : V) (acc : List Value)
    (ha : acc.length = 3) (hlo : 12 ≤ c.val) (hhi : c.val < 16) :
    (codeD p L g).StepAt ⟨.bld false c, v, 3, acc⟩ := by
  match acc, ha with
  | [a0, a1, a2], _ =>
    fin_cases c
    all_goals first
      | (norm_num at hlo; done)
      | (norm_num at hhi; done)
      | exact stepAt_bld3_first_12 hp v a0 a1 a2
      | exact stepAt_bld3_first_13 hp v a0 a1 a2
      | exact stepAt_bld3_first_14 hp v a0 a1 a2
      | exact stepAt_bld3_first_15 hp v a0 a1 a2

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax

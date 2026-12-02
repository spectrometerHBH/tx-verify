-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5LoadCheck

/-! # Checking the bias-load continuation intervals -/

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX

open Proof.Softmax.Data

theorem pre_checks : ∀ j : Fin 63,
    (Ref.Softmax.slook (680 + 2 * j.val)).isSome = true ∧ ldAt (680 + 2 * j.val) (263 + j.val) ∧
      Closed (preIvsW j.val) ((List.range (j.val + 1)).map preReg) = true ∧
      okPc (preIvsW j.val) (680 + 2 * j.val + 1) = true := by
  decide +kernel

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

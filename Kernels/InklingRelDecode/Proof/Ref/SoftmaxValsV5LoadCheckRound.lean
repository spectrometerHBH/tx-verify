-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5LoadCheck

/-! # Checking the bias-load continuation intervals -/

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX

open Proof.Softmax.Data

theorem nxt_checks : ∀ j : Fin 64,
    (Ref.Softmax.slook (1124 + 2 * j.val)).isSome = true ∧ ldAt (1124 + 2 * j.val) (nxtReg j.val) ∧
      Closed (nxtIvsW j.val) (packK ++ (List.range (j.val + 1)).map nxtReg) = true ∧
      okPc (nxtIvsW j.val) (1124 + 2 * j.val + 1) = true := by
  decide +kernel

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

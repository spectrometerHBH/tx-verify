-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5AdrCheck

/-! # Checking address preservation at softmax event sites -/

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX

theorem adrSitesPreloads : ((blkPcs.drop 29).take 64).all adrOk = true :=
  by decide +kernel

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

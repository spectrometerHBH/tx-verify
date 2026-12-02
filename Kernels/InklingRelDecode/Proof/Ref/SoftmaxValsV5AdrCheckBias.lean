-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5AdrCheck

/-! # Checking the softmax addresses at pcs 1000 to 1299 -/

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX

set_option maxRecDepth 100000 in
theorem adCheckBias : checkRange adIns 1000 300 = true :=
  by decide +kernel

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

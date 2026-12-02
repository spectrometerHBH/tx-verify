-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5AdrCheck

/-! # Checking the softmax addresses at pcs 1300 to 1799 -/

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX

set_option maxRecDepth 100000 in
theorem adCheckWindow : checkRange adIns 1300 500 = true :=
  by decide +kernel

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

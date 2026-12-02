-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5AdrCheck

/-! # Checking the softmax addresses at pcs 576 to 999 -/

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX

set_option maxRecDepth 100000 in
theorem adCheckSetup : checkRange adIns 576 424 = true :=
  by decide +kernel

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

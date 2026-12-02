-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5AdrCheck

/-! # Checking the softmax addresses at pcs 1800 to 2330 -/

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX

set_option maxRecDepth 100000 in
theorem adCheckTail : checkRange adIns 1800 531 = true :=
  by decide +kernel

theorem adCheckExit : checkRange adIns 2560 6 = true := by decide +kernel

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5WordsCheck

/-! # Checking bias words in each round -/

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX

theorem tabOk_p : TabOk .p = true := by decide +kernel
theorem tabOk_b : TabOk .b = true := by decide +kernel

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

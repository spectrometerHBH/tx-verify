-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxValsV5WordsCheck

/-! # Checking bias words at setup -/

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals
open PTX

theorem tabOk_a : TabOk .a = true := by decide +kernel

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxVals

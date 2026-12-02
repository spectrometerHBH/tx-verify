-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrictV5Tab

/-! # Checking the softmax register tags -/

public section

namespace PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict
open PTX

set_option maxRecDepth 100000 in
theorem table_ok : tableOk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ok_from : okFrom 574 (kernel.code.drop 574) = true := by decide +kernel

end PTX.Kernels.InklingRelDecode.Proof.Ref.SoftmaxStrict

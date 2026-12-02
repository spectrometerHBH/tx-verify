-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Audit.DecodePrep
-- Scope-qualified names reduce through Nat.repr.
import all Init.Data.ToString.Extra
import all Init.Data.Repr

/-! # Checking decoded instruction slices 1 through 3 -/

public section

namespace PTX.Kernels.InklingRelDecode.DecodeAudit

open PTX PTX.Decode

set_option maxRecDepth 100000

theorem code_0 : code env 0 ((instrs.drop 0).take 256) =
    .ok ((Decoded.kernel.code.drop 0).take 256) := by
  kernel_rfl

theorem code_1 : code env 256 ((instrs.drop 256).take 256) =
    .ok ((Decoded.kernel.code.drop 256).take 256) := by
  kernel_rfl

theorem code_2 : code env 512 ((instrs.drop 512).take 256) =
    .ok ((Decoded.kernel.code.drop 512).take 256) := by
  kernel_rfl

end PTX.Kernels.InklingRelDecode.DecodeAudit

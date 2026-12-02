-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Audit.DecodePrep
-- Scope-qualified names reduce through Nat.repr.
import all Init.Data.ToString.Extra
import all Init.Data.Repr

/-! # Checking decoded instruction slices 4 through 6 -/

public section

namespace PTX.Kernels.InklingRelDecode.DecodeAudit

open PTX PTX.Decode

set_option maxRecDepth 100000

theorem code_3 : code env 768 ((instrs.drop 768).take 256) =
    .ok ((Decoded.kernel.code.drop 768).take 256) := by
  kernel_rfl

theorem code_4 : code env 1024 ((instrs.drop 1024).take 256) =
    .ok ((Decoded.kernel.code.drop 1024).take 256) := by
  kernel_rfl

theorem code_5 : code env 1280 ((instrs.drop 1280).take 256) =
    .ok ((Decoded.kernel.code.drop 1280).take 256) := by
  kernel_rfl

end PTX.Kernels.InklingRelDecode.DecodeAudit

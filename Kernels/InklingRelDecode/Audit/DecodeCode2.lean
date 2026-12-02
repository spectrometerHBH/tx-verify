-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Audit.DecodePrep
-- Scope-qualified names reduce through Nat.repr.
import all Init.Data.ToString.Extra
import all Init.Data.Repr

/-! # Checking decoded instruction slices 7 through 9 -/

public section

namespace PTX.Kernels.InklingRelDecode.DecodeAudit

open PTX PTX.Decode

set_option maxRecDepth 100000

theorem code_6 : code env 1536 ((instrs.drop 1536).take 256) =
    .ok ((Decoded.kernel.code.drop 1536).take 256) := by
  kernel_rfl

theorem code_7 : code env 1792 ((instrs.drop 1792).take 256) =
    .ok ((Decoded.kernel.code.drop 1792).take 256) := by
  kernel_rfl

theorem code_8 : code env 2048 ((instrs.drop 2048).take 256) =
    .ok ((Decoded.kernel.code.drop 2048).take 256) := by
  kernel_rfl

end PTX.Kernels.InklingRelDecode.DecodeAudit

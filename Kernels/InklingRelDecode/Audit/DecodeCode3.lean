-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Audit.DecodePrep
-- Scope-qualified names reduce through Nat.repr.
import all Init.Data.ToString.Extra
import all Init.Data.Repr

/-! # Checking decoded instruction slices 10 through 12 -/

public section

namespace PTX.Kernels.InklingRelDecode.DecodeAudit

open PTX PTX.Decode

set_option maxRecDepth 100000

theorem code_9 : code env 2304 ((instrs.drop 2304).take 256) =
    .ok ((Decoded.kernel.code.drop 2304).take 256) := by
  kernel_rfl

theorem code_10 : code env 2560 ((instrs.drop 2560).take 256) =
    .ok ((Decoded.kernel.code.drop 2560).take 256) := by
  kernel_rfl

theorem code_11 : code env 2816 (instrs.drop 2816) = .ok (Decoded.kernel.code.drop 2816) := by
  kernel_rfl

end PTX.Kernels.InklingRelDecode.DecodeAudit

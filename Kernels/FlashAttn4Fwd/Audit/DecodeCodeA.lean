-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Audit.DecodePrep
-- The kernel unfolds `Nat.repr` in the scope-qualified names, so its body is imported.
import all Init.Data.ToString.Extra
import all Init.Data.Repr

/-! Slices 0-4 of `instrs` decode to the same slices of `Decoded.kernel.code`. -/

@[expose] public section

namespace PTX.Kernels.FlashAttn4Fwd.DecodeAudit

open PTX PTX.Decode

set_option maxRecDepth 100000

theorem code_0 : code env 0 ((instrs.drop 0).take 289) =
    .ok ((Decoded.kernel.code.drop 0).take 289) := by
  kernel_rfl

theorem code_1 : code env 289 ((instrs.drop 289).take 289) =
    .ok ((Decoded.kernel.code.drop 289).take 289) := by
  kernel_rfl

theorem code_2 : code env 578 ((instrs.drop 578).take 289) =
    .ok ((Decoded.kernel.code.drop 578).take 289) := by
  kernel_rfl

theorem code_3 : code env 867 ((instrs.drop 867).take 289) =
    .ok ((Decoded.kernel.code.drop 867).take 289) := by
  kernel_rfl

theorem code_4 : code env 1156 ((instrs.drop 1156).take 289) =
    .ok ((Decoded.kernel.code.drop 1156).take 289) := by
  kernel_rfl

end PTX.Kernels.FlashAttn4Fwd.DecodeAudit

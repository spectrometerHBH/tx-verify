-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Audit.DecodePrep
-- The kernel unfolds `Nat.repr` in the scope-qualified names, so its body is imported.
import all Init.Data.ToString.Extra
import all Init.Data.Repr

/-! Slices 9-12 of `instrs` decode to the same slices of `Decoded.kernel.code`. -/

@[expose] public section

namespace PTX.Kernels.FlashAttn4Fwd.DecodeAudit

open PTX PTX.Decode

set_option maxRecDepth 100000

theorem code_9 : code env 2601 ((instrs.drop 2601).take 289) =
    .ok ((Decoded.kernel.code.drop 2601).take 289) := by
  kernel_rfl

theorem code_10 : code env 2890 ((instrs.drop 2890).take 289) =
    .ok ((Decoded.kernel.code.drop 2890).take 289) := by
  kernel_rfl

theorem code_11 : code env 3179 ((instrs.drop 3179).take 289) =
    .ok ((Decoded.kernel.code.drop 3179).take 289) := by
  kernel_rfl

theorem code_12 : code env 3468 ((instrs.drop 3468).take 289) =
    .ok ((Decoded.kernel.code.drop 3468).take 289) := by
  kernel_rfl

end PTX.Kernels.FlashAttn4Fwd.DecodeAudit

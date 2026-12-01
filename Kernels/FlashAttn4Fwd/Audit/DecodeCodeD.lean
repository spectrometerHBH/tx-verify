-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Audit.DecodePrep
-- The kernel unfolds `Nat.repr` in the scope-qualified names, so its body is imported.
import all Init.Data.ToString.Extra
import all Init.Data.Repr

/-! Slices 13-16 of `instrs` decode to the same slices of `Decoded.kernel.code`. -/

@[expose] public section

namespace PTX.Kernels.FlashAttn4Fwd.DecodeAudit

open PTX PTX.Decode

set_option maxRecDepth 100000

theorem code_13 : code env 3757 ((instrs.drop 3757).take 289) =
    .ok ((Decoded.kernel.code.drop 3757).take 289) := by
  kernel_rfl

theorem code_14 : code env 4046 ((instrs.drop 4046).take 289) =
    .ok ((Decoded.kernel.code.drop 4046).take 289) := by
  kernel_rfl

theorem code_15 : code env 4335 ((instrs.drop 4335).take 289) =
    .ok ((Decoded.kernel.code.drop 4335).take 289) := by
  kernel_rfl

theorem code_16 : code env 4624 (instrs.drop 4624) = .ok (Decoded.kernel.code.drop 4624) := by
  kernel_rfl

end PTX.Kernels.FlashAttn4Fwd.DecodeAudit

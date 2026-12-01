-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Audit.DecodePrep
-- The kernel unfolds `Nat.repr` in the scope-qualified names, so its body is imported.
import all Init.Data.ToString.Extra
import all Init.Data.Repr

/-! Slices 5-8 of `instrs` decode to the same slices of `Decoded.kernel.code`. -/

@[expose] public section

namespace PTX.Kernels.FlashAttn4Fwd.DecodeAudit

open PTX PTX.Decode

set_option maxRecDepth 100000

theorem code_5 : code env 1445 ((instrs.drop 1445).take 289) =
    .ok ((Decoded.kernel.code.drop 1445).take 289) := by
  kernel_rfl

theorem code_6 : code env 1734 ((instrs.drop 1734).take 289) =
    .ok ((Decoded.kernel.code.drop 1734).take 289) := by
  kernel_rfl

theorem code_7 : code env 2023 ((instrs.drop 2023).take 289) =
    .ok ((Decoded.kernel.code.drop 2023).take 289) := by
  kernel_rfl

theorem code_8 : code env 2312 ((instrs.drop 2312).take 289) =
    .ok ((Decoded.kernel.code.drop 2312).take 289) := by
  kernel_rfl

end PTX.Kernels.FlashAttn4Fwd.DecodeAudit

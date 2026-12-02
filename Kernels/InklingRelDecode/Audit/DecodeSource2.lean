-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Audit.DecodePrep
-- Scope-qualified names reduce through Nat.repr.
import all Init.Data.ToString.Extra
import all Init.Data.Repr

/-! # Checking prepared source slice 3 -/

public section

namespace PTX.Kernels.InklingRelDecode.DecodeAudit

open PTX PTX.Decode

set_option maxRecDepth 100000

theorem source_2 : (prepare Generated.InklingRelDecode.module.globals source).map
    (fun p => (p.instrs.drop 1428).take 714) = .ok ((instrs.drop 1428).take 714) := by
  -- Stated against the closed part `instrs2`, the reduction compares only this slice.
  have h : (instrs.drop 1428).take 714 = instrs2 := by kernel_rfl
  rw [h]
  kernel_rfl

end PTX.Kernels.InklingRelDecode.DecodeAudit

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Audit.DecodePrep
-- Scope-qualified names reduce through Nat.repr.
import all Init.Data.ToString.Extra
import all Init.Data.Repr

/-! # Checking the decoded kernel header -/

public section

namespace PTX.Kernels.InklingRelDecode.DecodeAudit

open PTX PTX.Decode

set_option maxRecDepth 100000

theorem header_eq : (prepare Generated.InklingRelDecode.module.globals source).map
    (fun p => (p.env, p.header)) = .ok (env, Decoded.metadata) := by
  kernel_rfl

end PTX.Kernels.InklingRelDecode.DecodeAudit

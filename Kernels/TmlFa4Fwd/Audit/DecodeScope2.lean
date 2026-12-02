-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Audit.DecodePrep
import all Init.Data.ToString.Extra
import all Init.Data.Repr

@[expose] public section

namespace PTX.Kernels.TmlFa4Fwd.DecodeAudit
open PTX PTX.Decode PTX.Syntax

set_option maxRecDepth 100000

def resolved6 : List Statement := tml_audit_resolved% 4608 768

theorem resolved_6 :
    resolveScopePart (resolveScopes 1) ((source.body.drop 4608).take 768) rootBindings "" 4608 =
      .ok resolved6 := by
  kernel_rfl

def resolved7 : List Statement := tml_audit_resolved% 5376 768

theorem resolved_7 :
    resolveScopePart (resolveScopes 1) ((source.body.drop 5376).take 768) rootBindings "" 5376 =
      .ok resolved7 := by
  kernel_rfl

def resolved8 : List Statement := tml_audit_resolved% 6144 768

theorem resolved_8 :
    resolveScopePart (resolveScopes 1) ((source.body.drop 6144).take 768) rootBindings "" 6144 =
      .ok resolved8 := by
  kernel_rfl

theorem depth_6 : scopeDepth ((source.body.drop 4608).take 768) = 2 := by
  kernel_rfl

theorem depth_7 : scopeDepth ((source.body.drop 5376).take 768) = 2 := by
  kernel_rfl

theorem depth_8 : scopeDepth ((source.body.drop 6144).take 768) = 2 := by
  kernel_rfl

end PTX.Kernels.TmlFa4Fwd.DecodeAudit

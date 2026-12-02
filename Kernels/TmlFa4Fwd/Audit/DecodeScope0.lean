-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Audit.DecodePrep
import all Init.Data.ToString.Extra
import all Init.Data.Repr

@[expose] public section

namespace PTX.Kernels.TmlFa4Fwd.DecodeAudit
open PTX PTX.Decode PTX.Syntax

set_option maxRecDepth 100000

def resolved0 : List Statement := tml_audit_resolved% 0 768

theorem resolved_0 :
    resolveScopePart (resolveScopes 1) ((source.body.drop 0).take 768) rootBindings "" 0 =
      .ok resolved0 := by
  kernel_rfl

def resolved1 : List Statement := tml_audit_resolved% 768 768

theorem resolved_1 :
    resolveScopePart (resolveScopes 1) ((source.body.drop 768).take 768) rootBindings "" 768 =
      .ok resolved1 := by
  kernel_rfl

def resolved2 : List Statement := tml_audit_resolved% 1536 768

theorem resolved_2 :
    resolveScopePart (resolveScopes 1) ((source.body.drop 1536).take 768) rootBindings "" 1536 =
      .ok resolved2 := by
  kernel_rfl

theorem depth_0 : scopeDepth ((source.body.drop 0).take 768) = 2 := by
  kernel_rfl

theorem depth_1 : scopeDepth ((source.body.drop 768).take 768) = 2 := by
  kernel_rfl

theorem depth_2 : scopeDepth ((source.body.drop 1536).take 768) = 2 := by
  kernel_rfl

end PTX.Kernels.TmlFa4Fwd.DecodeAudit

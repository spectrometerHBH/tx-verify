-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Audit.DecodePrep
import all Init.Data.ToString.Extra
import all Init.Data.Repr

@[expose] public section

namespace PTX.Kernels.TmlFa4Fwd.DecodeAudit
open PTX PTX.Decode PTX.Syntax

set_option maxRecDepth 100000

def resolved3 : List Statement := tml_audit_resolved% 2304 768

theorem resolved_3 :
    resolveScopePart (resolveScopes 1) ((source.body.drop 2304).take 768) rootBindings "" 2304 =
      .ok resolved3 := by
  kernel_rfl

def resolved4 : List Statement := tml_audit_resolved% 3072 768

theorem resolved_4 :
    resolveScopePart (resolveScopes 1) ((source.body.drop 3072).take 768) rootBindings "" 3072 =
      .ok resolved4 := by
  kernel_rfl

def resolved5 : List Statement := tml_audit_resolved% 3840 768

theorem resolved_5 :
    resolveScopePart (resolveScopes 1) ((source.body.drop 3840).take 768) rootBindings "" 3840 =
      .ok resolved5 := by
  kernel_rfl

theorem depth_3 : scopeDepth ((source.body.drop 2304).take 768) = 2 := by
  kernel_rfl

theorem depth_4 : scopeDepth ((source.body.drop 3072).take 768) = 2 := by
  kernel_rfl

theorem depth_5 : scopeDepth ((source.body.drop 3840).take 768) = 1 := by
  kernel_rfl

end PTX.Kernels.TmlFa4Fwd.DecodeAudit

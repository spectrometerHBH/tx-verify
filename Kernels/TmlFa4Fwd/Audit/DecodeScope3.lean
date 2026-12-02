-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Audit.DecodePrep
import all Init.Data.ToString.Extra
import all Init.Data.Repr

@[expose] public section

namespace PTX.Kernels.TmlFa4Fwd.DecodeAudit
open PTX PTX.Decode PTX.Syntax

set_option maxRecDepth 100000

def resolved9 : List Statement := tml_audit_resolved% 6912 768

theorem resolved_9 :
    resolveScopePart (resolveScopes 1) ((source.body.drop 6912).take 768) rootBindings "" 6912 =
      .ok resolved9 := by
  kernel_rfl

def resolved10 : List Statement := tml_audit_resolved% 7680 768

theorem resolved_10 :
    resolveScopePart (resolveScopes 1) ((source.body.drop 7680).take 768) rootBindings "" 7680 =
      .ok resolved10 := by
  kernel_rfl

def resolved11 : List Statement := tml_audit_resolved% 8448 420

theorem resolved_11 :
    resolveScopePart (resolveScopes 1) (source.body.drop 8448) rootBindings "" 8448 =
      .ok resolved11 := by
  kernel_rfl

theorem depth_9 : scopeDepth ((source.body.drop 6912).take 768) = 2 := by
  kernel_rfl

theorem depth_10 : scopeDepth ((source.body.drop 7680).take 768) = 2 := by
  kernel_rfl

theorem depth_11 : scopeDepth (source.body.drop 8448) = 2 := by
  kernel_rfl

end PTX.Kernels.TmlFa4Fwd.DecodeAudit

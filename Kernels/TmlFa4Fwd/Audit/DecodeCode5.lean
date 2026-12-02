-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Audit.DecodePrep
public import Kernels.TmlFa4Fwd.Data.Decoded
import all Init.Data.ToString.Extra
import all Init.Data.Repr

public section

namespace PTX.Kernels.TmlFa4Fwd.DecodeAudit
open PTX PTX.Decode

set_option maxRecDepth 100000

theorem code_30 : code env 7680 ((instrs.drop 7680).take 256) =
    .ok ((Decoded.kernel.code.drop 7680).take 256) := by
  kernel_rfl

theorem code_31 : code env 7936 ((instrs.drop 7936).take 256) =
    .ok ((Decoded.kernel.code.drop 7936).take 256) := by
  kernel_rfl

theorem code_32 : code env 8192 ((instrs.drop 8192).take 256) =
    .ok ((Decoded.kernel.code.drop 8192).take 256) := by
  kernel_rfl

theorem code_33 : code env 8448 ((instrs.drop 8448).take 256) =
    .ok ((Decoded.kernel.code.drop 8448).take 256) := by
  kernel_rfl

theorem code_34 : code env 8704 ((instrs.drop 8704).take 256) =
    .ok ((Decoded.kernel.code.drop 8704).take 256) := by
  kernel_rfl

theorem code_35 : code env 8960 (instrs.drop 8960) =
    .ok (Decoded.kernel.code.drop 8960) := by
  kernel_rfl

end PTX.Kernels.TmlFa4Fwd.DecodeAudit

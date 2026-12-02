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

theorem code_18 : code env 4608 ((instrs.drop 4608).take 256) =
    .ok ((Decoded.kernel.code.drop 4608).take 256) := by
  kernel_rfl

theorem code_19 : code env 4864 ((instrs.drop 4864).take 256) =
    .ok ((Decoded.kernel.code.drop 4864).take 256) := by
  kernel_rfl

theorem code_20 : code env 5120 ((instrs.drop 5120).take 256) =
    .ok ((Decoded.kernel.code.drop 5120).take 256) := by
  kernel_rfl

theorem code_21 : code env 5376 ((instrs.drop 5376).take 256) =
    .ok ((Decoded.kernel.code.drop 5376).take 256) := by
  kernel_rfl

theorem code_22 : code env 5632 ((instrs.drop 5632).take 256) =
    .ok ((Decoded.kernel.code.drop 5632).take 256) := by
  kernel_rfl

theorem code_23 : code env 5888 ((instrs.drop 5888).take 256) =
    .ok ((Decoded.kernel.code.drop 5888).take 256) := by
  kernel_rfl

end PTX.Kernels.TmlFa4Fwd.DecodeAudit

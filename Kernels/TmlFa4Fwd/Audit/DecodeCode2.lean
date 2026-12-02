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

theorem code_12 : code env 3072 ((instrs.drop 3072).take 256) =
    .ok ((Decoded.kernel.code.drop 3072).take 256) := by
  kernel_rfl

theorem code_13 : code env 3328 ((instrs.drop 3328).take 256) =
    .ok ((Decoded.kernel.code.drop 3328).take 256) := by
  kernel_rfl

theorem code_14 : code env 3584 ((instrs.drop 3584).take 256) =
    .ok ((Decoded.kernel.code.drop 3584).take 256) := by
  kernel_rfl

theorem code_15 : code env 3840 ((instrs.drop 3840).take 256) =
    .ok ((Decoded.kernel.code.drop 3840).take 256) := by
  kernel_rfl

theorem code_16 : code env 4096 ((instrs.drop 4096).take 256) =
    .ok ((Decoded.kernel.code.drop 4096).take 256) := by
  kernel_rfl

theorem code_17 : code env 4352 ((instrs.drop 4352).take 256) =
    .ok ((Decoded.kernel.code.drop 4352).take 256) := by
  kernel_rfl

end PTX.Kernels.TmlFa4Fwd.DecodeAudit

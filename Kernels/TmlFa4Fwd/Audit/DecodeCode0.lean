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

theorem code_0 : code env 0 ((instrs.drop 0).take 256) =
    .ok ((Decoded.kernel.code.drop 0).take 256) := by
  kernel_rfl

theorem code_1 : code env 256 ((instrs.drop 256).take 256) =
    .ok ((Decoded.kernel.code.drop 256).take 256) := by
  kernel_rfl

theorem code_2 : code env 512 ((instrs.drop 512).take 256) =
    .ok ((Decoded.kernel.code.drop 512).take 256) := by
  kernel_rfl

theorem code_3 : code env 768 ((instrs.drop 768).take 256) =
    .ok ((Decoded.kernel.code.drop 768).take 256) := by
  kernel_rfl

theorem code_4 : code env 1024 ((instrs.drop 1024).take 256) =
    .ok ((Decoded.kernel.code.drop 1024).take 256) := by
  kernel_rfl

theorem code_5 : code env 1280 ((instrs.drop 1280).take 256) =
    .ok ((Decoded.kernel.code.drop 1280).take 256) := by
  kernel_rfl

end PTX.Kernels.TmlFa4Fwd.DecodeAudit

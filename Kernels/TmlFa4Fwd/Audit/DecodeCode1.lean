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

theorem code_6 : code env 1536 ((instrs.drop 1536).take 256) =
    .ok ((Decoded.kernel.code.drop 1536).take 256) := by
  kernel_rfl

theorem code_7 : code env 1792 ((instrs.drop 1792).take 256) =
    .ok ((Decoded.kernel.code.drop 1792).take 256) := by
  kernel_rfl

theorem code_8 : code env 2048 ((instrs.drop 2048).take 256) =
    .ok ((Decoded.kernel.code.drop 2048).take 256) := by
  kernel_rfl

theorem code_9 : code env 2304 ((instrs.drop 2304).take 256) =
    .ok ((Decoded.kernel.code.drop 2304).take 256) := by
  kernel_rfl

theorem code_10 : code env 2560 ((instrs.drop 2560).take 256) =
    .ok ((Decoded.kernel.code.drop 2560).take 256) := by
  kernel_rfl

theorem code_11 : code env 2816 ((instrs.drop 2816).take 256) =
    .ok ((Decoded.kernel.code.drop 2816).take 256) := by
  kernel_rfl

end PTX.Kernels.TmlFa4Fwd.DecodeAudit

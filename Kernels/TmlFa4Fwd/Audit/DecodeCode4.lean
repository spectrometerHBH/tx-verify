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

theorem code_24 : code env 6144 ((instrs.drop 6144).take 256) =
    .ok ((Decoded.kernel.code.drop 6144).take 256) := by
  kernel_rfl

theorem code_25 : code env 6400 ((instrs.drop 6400).take 256) =
    .ok ((Decoded.kernel.code.drop 6400).take 256) := by
  kernel_rfl

theorem code_26 : code env 6656 ((instrs.drop 6656).take 256) =
    .ok ((Decoded.kernel.code.drop 6656).take 256) := by
  kernel_rfl

theorem code_27 : code env 6912 ((instrs.drop 6912).take 256) =
    .ok ((Decoded.kernel.code.drop 6912).take 256) := by
  kernel_rfl

theorem code_28 : code env 7168 ((instrs.drop 7168).take 256) =
    .ok ((Decoded.kernel.code.drop 7168).take 256) := by
  kernel_rfl

theorem code_29 : code env 7424 ((instrs.drop 7424).take 256) =
    .ok ((Decoded.kernel.code.drop 7424).take 256) := by
  kernel_rfl

end PTX.Kernels.TmlFa4Fwd.DecodeAudit

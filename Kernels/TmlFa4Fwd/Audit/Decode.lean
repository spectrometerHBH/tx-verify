-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Data.Decoded
public import Kernels.TmlFa4Fwd.Ptx
public import Tactics.KernelRfl
public import Core.Source.Decode
import all Init.Data.ToString.Extra
import all Init.Data.Repr

@[expose] public section

/-! The frozen production PTX decodes to the exact 9206-instruction program `Decoded.kernel`,
certified by one kernel reduction of the Core decoder. -/
namespace PTX.Kernels.TmlFa4Fwd

set_option linter.style.longLine false
set_option maxRecDepth 200000 in
theorem decode_eq : Decode.kernelIn Generated.TmlFa4Fwd.module.globals
    Generated.TmlFa4Fwd.kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_object_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gmemalign16o1i64div8_0 =
    .ok Decoded.kernel := by
  kernel_rfl

end PTX.Kernels.TmlFa4Fwd

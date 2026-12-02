-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Audit.DecodeHeader
public import Kernels.TmlFa4Fwd.Audit.DecodeSource0
public import Kernels.TmlFa4Fwd.Audit.DecodeSource1
public import Kernels.TmlFa4Fwd.Audit.DecodeSource2
public import Kernels.TmlFa4Fwd.Audit.DecodeSource3
public import Kernels.TmlFa4Fwd.Audit.DecodeCode00
public import Kernels.TmlFa4Fwd.Audit.DecodeCode01
public import Kernels.TmlFa4Fwd.Audit.DecodeCode02
public import Kernels.TmlFa4Fwd.Audit.DecodeCode03
public import Kernels.TmlFa4Fwd.Audit.DecodeCode04
public import Kernels.TmlFa4Fwd.Audit.DecodeCode05
public import Kernels.TmlFa4Fwd.Audit.DecodeCode06
public import Kernels.TmlFa4Fwd.Audit.DecodeCode07
public import Kernels.TmlFa4Fwd.Audit.DecodeCode08
public import Kernels.TmlFa4Fwd.Audit.DecodeCode09
public import Kernels.TmlFa4Fwd.Audit.DecodeCode10
public import Kernels.TmlFa4Fwd.Audit.DecodeCode11
public import Kernels.TmlFa4Fwd.Audit.DecodeCode12
public import Kernels.TmlFa4Fwd.Audit.DecodeCode13
public import Kernels.TmlFa4Fwd.Audit.DecodeCode14
public import Kernels.TmlFa4Fwd.Audit.DecodeCode15
public import Kernels.TmlFa4Fwd.Audit.DecodeCode16
public import Kernels.TmlFa4Fwd.Audit.DecodeCode17

@[expose] public section

/-! The frozen production PTX of the tml-fa4 SM100 forward kernel decodes to the exact
9206-instruction program `Decoded.kernel`. The Core decoder `Decode.kernelIn` is checked by
kernel reduction in parts that build in parallel: `header_eq` and `source_*` for what
`Decode.prepare` computes, and `code_*` for consecutive slices of the instruction list;
`Lemmas/Kernel/DecodeChunks.lean` assembles them. -/

namespace PTX.Kernels.TmlFa4Fwd

open PTX PTX.Decode DecodeAudit

-- The generated name of the kernel function is longer than a line.
set_option linter.style.longLine false

theorem decode_eq : Decode.kernelIn Generated.TmlFa4Fwd.module.globals
    Generated.TmlFa4Fwd.kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_object_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gmemalign16o1i64div8_0 =
    .ok Decoded.kernel :=
  kernelIn_of_parts header_eq
    (map_drop_chunk source_0 (map_drop_chunk source_1 (map_drop_chunk source_2 (source_3))))
    (code_chunk code_0
      (code_chunk code_1
      (code_chunk code_2
      (code_chunk code_3
      (code_chunk code_4
      (code_chunk code_5
      (code_chunk code_6
      (code_chunk code_7
      (code_chunk code_8
      (code_chunk code_9
      (code_chunk code_10
      (code_chunk code_11
      (code_chunk code_12
      (code_chunk code_13
      (code_chunk code_14
      (code_chunk code_15
      (code_chunk code_16
      (code_17))))))))))))))))))

end PTX.Kernels.TmlFa4Fwd

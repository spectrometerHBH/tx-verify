-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Cert.Shard0

@[expose] public section

set_option linter.style.longLine false

namespace PTX.Kernels.TmlFa4Fwd.Flow
open PTX PTX.V5.Cert PTX.Kernels.TmlFa4Fwd.Proof.Shard0

theorem code_0 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[0]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 1],
          srcs := [PTX.Opnd.localSym 0] } } :=
  codeSlice_at shardCode_ok (i := 0) rfl

theorem code_1 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
                16gmemalign16o1i64div8_0_param_1" true, off := 40 }, dsts := [some 7495],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 1) rfl

theorem code_2 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
                16gmemalign16o1i64div8_0_param_1" true, off := 32 }, dsts := [some 7494],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 2) rfl

theorem code_3 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
                16gmemalign16o1i64div8_0_param_1" true, off := 24 }, dsts := [some 7493],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 3) rfl

theorem code_4 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 2, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
                16gmemalign16o1i64div8_0_param_1" true, off := 8 }, dsts := [some 1663, some 1664],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 4) rfl

theorem code_5 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
                16gmemalign16o1i64div8_0_param_1" true, off := 0 }, dsts := [some 7492], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 5) rfl

theorem code_6 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
                16gmemalign16o1i64div8_0_param_2" true, off := 40 }, dsts := [some 7499],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 6) rfl

theorem code_7 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
                16gmemalign16o1i64div8_0_param_2" true, off := 32 }, dsts := [some 7498],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 7) rfl

theorem code_8 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
                16gmemalign16o1i64div8_0_param_2" true, off := 24 }, dsts := [some 7497],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 8) rfl

theorem code_9 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
                16gmemalign16o1i64div8_0_param_2" true, off := 0 }, dsts := [some 7496], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 9) rfl

theorem code_10 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[10]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
                16gmemalign16o1i64div8_0_param_4" true, off := 16 }, dsts := [some 7501],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 10) rfl

theorem code_11 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[11]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
                16gmemalign16o1i64div8_0_param_4" true, off := 0 }, dsts := [some 7500], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 11) rfl

theorem code_12 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[12]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
                16gmemalign16o1i64div8_0_param_5" true, off := 0 }, dsts := [some 7502], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 12) rfl

theorem code_13 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[13]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
                16gmemalign16o1i64div8_0_param_6" true, off := 0 }, dsts := [some 7503], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 13) rfl

theorem code_14 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[14]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
                16gmemalign16o1i64div8_0_param_7" true, off := 16 }, dsts := [some 7505],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 14) rfl

theorem code_15 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[15]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
                16gmemalign16o1i64div8_0_param_7" true, off := 0 }, dsts := [some 7504], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 15) rfl

theorem code_16 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[16]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7291],
          srcs := [PTX.Opnd.paramSym
              "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_object\
              _at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gm\
              emalign16o1i64div8_0_param_9"] } } :=
  codeSlice_at shardCode_ok (i := 16) rfl

theorem code_17 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[17]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7290],
          srcs := [PTX.Opnd.paramSym
              "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_object\
              _at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gm\
              emalign16o1i64div8_0_param_10"] } } :=
  codeSlice_at shardCode_ok (i := 17) rfl

theorem code_18 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[18]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7289],
          srcs := [PTX.Opnd.paramSym
              "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_object\
              _at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf16gm\
              emalign16o1i64div8_0_param_11"] } } :=
  codeSlice_at shardCode_ok (i := 18) rfl

theorem code_19 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[19]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
                16gmemalign16o1i64div8_0_param_24" true, off := 0 }, dsts := [some 7506],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 19) rfl

theorem code_20 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[20]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.u) 64, sat := false,
          dsts := [some 7292], srcs := [PTX.Opnd.reg 1, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 20) rfl

theorem code_21 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[21]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.u) 64, sat := false,
          dsts := [some 7293], srcs := [PTX.Opnd.reg 1, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 21) rfl

theorem code_22 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[22]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.u) 64, sat := false,
          dsts := [some 7294], srcs := [PTX.Opnd.reg 1, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 22) rfl

theorem code_23 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[23]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.u) 64, sat := false,
          dsts := [some 7295], srcs := [PTX.Opnd.reg 1, PTX.Opnd.imm 96] } } :=
  codeSlice_at shardCode_ok (i := 23) rfl

theorem code_24 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[24]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1665],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 24) rfl

theorem code_25 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[25]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2535], srcs := [PTX.Opnd.reg 1665, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 25) rfl

theorem code_26 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[26]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 1061],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.tid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 26) rfl

theorem code_27 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[27]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 1666],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.tid, dim := some (PTX.Dim.y) }] } } :=
  codeSlice_at shardCode_ok (i := 27) rfl

theorem code_28 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[28]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 1667],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.tid, dim := some (PTX.Dim.z) }] } } :=
  codeSlice_at shardCode_ok (i := 28) rfl

theorem code_29 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[29]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 1668],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.ntid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 29) rfl

theorem code_30 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[30]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 1669],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.ntid, dim := some (PTX.Dim.y) }] } } :=
  codeSlice_at shardCode_ok (i := 30) rfl

theorem code_31 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[31]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1670],
          srcs := [PTX.Opnd.reg 1669, PTX.Opnd.reg 1667, PTX.Opnd.reg 1666] } } :=
  codeSlice_at shardCode_ok (i := 31) rfl

theorem code_32 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[32]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1671],
          srcs := [PTX.Opnd.reg 1670, PTX.Opnd.reg 1668, PTX.Opnd.reg 1061] } } :=
  codeSlice_at shardCode_ok (i := 32) rfl

theorem code_33 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[33]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1672], srcs := [PTX.Opnd.reg 1671, PTX.Opnd.imm 5] } } :=
  codeSlice_at shardCode_ok (i := 33) rfl

theorem code_34 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[34]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1673], srcs := [PTX.Opnd.reg 1672, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 34) rfl

theorem code_35 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[35]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1062], srcs := [PTX.Opnd.reg 1673, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 35) rfl

theorem code_36 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[36]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 18], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 36) rfl

theorem code_37 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[37]? = some
    { guard := some (18, false), op := PTX.Op.bra 44 false } :=
  codeSlice_at shardCode_ok (i := 37) rfl

theorem code_38 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[38]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 7507 (PTX.Opnd.reg 7291)) } :=
  codeSlice_at shardCode_ok (i := 38) rfl

theorem code_39 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[39]? = some
    { guard := none, op := PTX.Op.prefetchTensorMap true 64 (PTX.Opnd.reg 7507) } :=
  codeSlice_at shardCode_ok (i := 39) rfl

theorem code_40 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[40]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 7508 (PTX.Opnd.reg 7290)) } :=
  codeSlice_at shardCode_ok (i := 40) rfl

theorem code_41 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[41]? = some
    { guard := none, op := PTX.Op.prefetchTensorMap true 64 (PTX.Opnd.reg 7508) } :=
  codeSlice_at shardCode_ok (i := 41) rfl

theorem code_42 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[42]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 7509 (PTX.Opnd.reg 7289)) } :=
  codeSlice_at shardCode_ok (i := 42) rfl

theorem code_43 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[43]? = some
    { guard := none, op := PTX.Op.prefetchTensorMap true 64 (PTX.Opnd.reg 7509) } :=
  codeSlice_at shardCode_ok (i := 43) rfl

theorem code_44 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[44]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 19], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 44) rfl

theorem code_45 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[45]? = some
    { guard := some (19, false), op := PTX.Op.bra 52 false } :=
  codeSlice_at shardCode_ok (i := 45) rfl

theorem code_46 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[46]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1674, some 20], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 46) rfl

theorem code_47 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[47]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 21],
          srcs := [PTX.Opnd.reg 20] } } :=
  codeSlice_at shardCode_ok (i := 47) rfl

theorem code_48 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[48]? = some
    { guard := some (21, false), op := PTX.Op.bra 52 false } :=
  codeSlice_at shardCode_ok (i := 48) rfl

theorem code_49 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[49]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1675],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 49) rfl

theorem code_50 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[50]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 0 (PTX.Opnd.reg 1675) } :=
  codeSlice_at shardCode_ok (i := 50) rfl

theorem code_51 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[51]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 8 (PTX.Opnd.reg 1675) } :=
  codeSlice_at shardCode_ok (i := 51) rfl

theorem code_52 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[52]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1063], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 52) rfl

theorem code_53 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[53]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 22], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 53) rfl

theorem code_54 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[54]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1064], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 16] } } :=
  codeSlice_at shardCode_ok (i := 54) rfl

theorem code_55 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[55]? = some
    { guard := some (22, false), op := PTX.Op.bra 69 false } :=
  codeSlice_at shardCode_ok (i := 55) rfl

theorem code_56 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[56]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1676, some 23], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 56) rfl

theorem code_57 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[57]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 24],
          srcs := [PTX.Opnd.reg 23] } } :=
  codeSlice_at shardCode_ok (i := 57) rfl

theorem code_58 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[58]? = some
    { guard := some (24, false), op := PTX.Op.bra 62 false } :=
  codeSlice_at shardCode_ok (i := 58) rfl

theorem code_59 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[59]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1677],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 59) rfl

theorem code_60 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[60]? = some
    { guard := none, op := PTX.Op.mbarInit 1064 0 (PTX.Opnd.reg 1677) } :=
  codeSlice_at shardCode_ok (i := 60) rfl

theorem code_61 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[61]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 24 (PTX.Opnd.reg 1677) } :=
  codeSlice_at shardCode_ok (i := 61) rfl

theorem code_62 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[62]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1678, some 25], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 62) rfl

theorem code_63 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[63]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 26],
          srcs := [PTX.Opnd.reg 25] } } :=
  codeSlice_at shardCode_ok (i := 63) rfl

theorem code_64 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[64]? = some
    { guard := some (26, false), op := PTX.Op.bra 69 false } :=
  codeSlice_at shardCode_ok (i := 64) rfl

theorem code_65 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[65]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1679],
          srcs := [PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 65) rfl

theorem code_66 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[66]? = some
    { guard := none, op := PTX.Op.mbarInit 1063 0 (PTX.Opnd.reg 1679) } :=
  codeSlice_at shardCode_ok (i := 66) rfl

theorem code_67 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[67]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 40 (PTX.Opnd.reg 1679) } :=
  codeSlice_at shardCode_ok (i := 67) rfl

theorem code_68 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[68]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 48 (PTX.Opnd.reg 1679) } :=
  codeSlice_at shardCode_ok (i := 68) rfl

theorem code_69 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[69]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1065], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 80] } } :=
  codeSlice_at shardCode_ok (i := 69) rfl

theorem code_70 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[70]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 27], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 70) rfl

theorem code_71 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[71]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1066], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 56] } } :=
  codeSlice_at shardCode_ok (i := 71) rfl

theorem code_72 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[72]? = some
    { guard := some (27, false), op := PTX.Op.bra 86 false } :=
  codeSlice_at shardCode_ok (i := 72) rfl

theorem code_73 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[73]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1680, some 28], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 73) rfl

theorem code_74 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[74]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 29],
          srcs := [PTX.Opnd.reg 28] } } :=
  codeSlice_at shardCode_ok (i := 74) rfl

theorem code_75 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[75]? = some
    { guard := some (29, false), op := PTX.Op.bra 80 false } :=
  codeSlice_at shardCode_ok (i := 75) rfl

theorem code_76 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[76]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1681],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 76) rfl

theorem code_77 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[77]? = some
    { guard := none, op := PTX.Op.mbarInit 1066 0 (PTX.Opnd.reg 1681) } :=
  codeSlice_at shardCode_ok (i := 77) rfl

theorem code_78 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[78]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 64 (PTX.Opnd.reg 1681) } :=
  codeSlice_at shardCode_ok (i := 78) rfl

theorem code_79 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[79]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 72 (PTX.Opnd.reg 1681) } :=
  codeSlice_at shardCode_ok (i := 79) rfl

theorem code_80 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[80]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1682, some 30], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 80) rfl

theorem code_81 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[81]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 31],
          srcs := [PTX.Opnd.reg 30] } } :=
  codeSlice_at shardCode_ok (i := 81) rfl

theorem code_82 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[82]? = some
    { guard := some (31, false), op := PTX.Op.bra 86 false } :=
  codeSlice_at shardCode_ok (i := 82) rfl

theorem code_83 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[83]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1683],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 83) rfl

theorem code_84 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[84]? = some
    { guard := none, op := PTX.Op.mbarInit 1065 0 (PTX.Opnd.reg 1683) } :=
  codeSlice_at shardCode_ok (i := 84) rfl

theorem code_85 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[85]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 88 (PTX.Opnd.reg 1683) } :=
  codeSlice_at shardCode_ok (i := 85) rfl

theorem code_86 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[86]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1067], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 86) rfl

theorem code_87 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[87]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 32], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 87) rfl

theorem code_88 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[88]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1068], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 96] } } :=
  codeSlice_at shardCode_ok (i := 88) rfl

theorem code_89 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[89]? = some
    { guard := some (32, false), op := PTX.Op.bra 102 false } :=
  codeSlice_at shardCode_ok (i := 89) rfl

theorem code_90 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[90]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1684, some 33], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 90) rfl

theorem code_91 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[91]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 34],
          srcs := [PTX.Opnd.reg 33] } } :=
  codeSlice_at shardCode_ok (i := 91) rfl

theorem code_92 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[92]? = some
    { guard := some (34, false), op := PTX.Op.bra 96 false } :=
  codeSlice_at shardCode_ok (i := 92) rfl

theorem code_93 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[93]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1685],
          srcs := [PTX.Opnd.imm 256] } } :=
  codeSlice_at shardCode_ok (i := 93) rfl

theorem code_94 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[94]? = some
    { guard := none, op := PTX.Op.mbarInit 1068 0 (PTX.Opnd.reg 1685) } :=
  codeSlice_at shardCode_ok (i := 94) rfl

theorem code_95 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[95]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 104 (PTX.Opnd.reg 1685) } :=
  codeSlice_at shardCode_ok (i := 95) rfl

theorem code_96 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[96]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1686, some 35], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 96) rfl

theorem code_97 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[97]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 36],
          srcs := [PTX.Opnd.reg 35] } } :=
  codeSlice_at shardCode_ok (i := 97) rfl

theorem code_98 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[98]? = some
    { guard := some (36, false), op := PTX.Op.bra 102 false } :=
  codeSlice_at shardCode_ok (i := 98) rfl

theorem code_99 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[99]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1687],
          srcs := [PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 99) rfl

theorem code_100 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[100]? = some
    { guard := none, op := PTX.Op.mbarInit 1067 0 (PTX.Opnd.reg 1687) } :=
  codeSlice_at shardCode_ok (i := 100) rfl

theorem code_101 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[101]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 120 (PTX.Opnd.reg 1687) } :=
  codeSlice_at shardCode_ok (i := 101) rfl

theorem code_102 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[102]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6495], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 144] } } :=
  codeSlice_at shardCode_ok (i := 102) rfl

theorem code_103 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[103]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 37], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 103) rfl

theorem code_104 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[104]? = some
    { guard := some (37, false), op := PTX.Op.bra 117 false } :=
  codeSlice_at shardCode_ok (i := 104) rfl

theorem code_105 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[105]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1688, some 38], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 105) rfl

theorem code_106 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[106]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 39],
          srcs := [PTX.Opnd.reg 38] } } :=
  codeSlice_at shardCode_ok (i := 106) rfl

theorem code_107 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[107]? = some
    { guard := some (39, false), op := PTX.Op.bra 111 false } :=
  codeSlice_at shardCode_ok (i := 107) rfl

theorem code_108 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[108]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1689],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 108) rfl

theorem code_109 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[109]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 128 (PTX.Opnd.reg 1689) } :=
  codeSlice_at shardCode_ok (i := 109) rfl

theorem code_110 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[110]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 136 (PTX.Opnd.reg 1689) } :=
  codeSlice_at shardCode_ok (i := 110) rfl

theorem code_111 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[111]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1690, some 40], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 111) rfl

theorem code_112 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[112]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 41],
          srcs := [PTX.Opnd.reg 40] } } :=
  codeSlice_at shardCode_ok (i := 112) rfl

theorem code_113 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[113]? = some
    { guard := some (41, false), op := PTX.Op.bra 117 false } :=
  codeSlice_at shardCode_ok (i := 113) rfl

theorem code_114 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[114]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1691],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 114) rfl

theorem code_115 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[115]? = some
    { guard := none, op := PTX.Op.mbarInit 6495 0 (PTX.Opnd.reg 1691) } :=
  codeSlice_at shardCode_ok (i := 115) rfl

theorem code_116 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[116]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 152 (PTX.Opnd.reg 1691) } :=
  codeSlice_at shardCode_ok (i := 116) rfl

theorem code_117 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[117]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 42], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 117) rfl

theorem code_118 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[118]? = some
    { guard := some (42, false), op := PTX.Op.bra 131 false } :=
  codeSlice_at shardCode_ok (i := 118) rfl

theorem code_119 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[119]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1692, some 43], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 119) rfl

theorem code_120 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[120]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 44],
          srcs := [PTX.Opnd.reg 43] } } :=
  codeSlice_at shardCode_ok (i := 120) rfl

theorem code_121 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[121]? = some
    { guard := some (44, false), op := PTX.Op.bra 125 false } :=
  codeSlice_at shardCode_ok (i := 121) rfl

theorem code_122 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[122]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1693],
          srcs := [PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 122) rfl

theorem code_123 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[123]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 160 (PTX.Opnd.reg 1693) } :=
  codeSlice_at shardCode_ok (i := 123) rfl

theorem code_124 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[124]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 168 (PTX.Opnd.reg 1693) } :=
  codeSlice_at shardCode_ok (i := 124) rfl

theorem code_125 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[125]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1694, some 45], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 125) rfl

theorem code_126 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[126]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 46],
          srcs := [PTX.Opnd.reg 45] } } :=
  codeSlice_at shardCode_ok (i := 126) rfl

theorem code_127 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[127]? = some
    { guard := some (46, false), op := PTX.Op.bra 131 false } :=
  codeSlice_at shardCode_ok (i := 127) rfl

theorem code_128 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[128]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1695],
          srcs := [PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 128) rfl

theorem code_129 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[129]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 176 (PTX.Opnd.reg 1695) } :=
  codeSlice_at shardCode_ok (i := 129) rfl

theorem code_130 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[130]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 184 (PTX.Opnd.reg 1695) } :=
  codeSlice_at shardCode_ok (i := 130) rfl

theorem code_131 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[131]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2390], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 208] } } :=
  codeSlice_at shardCode_ok (i := 131) rfl

theorem code_132 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[132]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 47], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 132) rfl

theorem code_133 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[133]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1069], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 192] } } :=
  codeSlice_at shardCode_ok (i := 133) rfl

theorem code_134 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[134]? = some
    { guard := some (47, false), op := PTX.Op.bra 147 false } :=
  codeSlice_at shardCode_ok (i := 134) rfl

theorem code_135 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[135]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1696, some 48], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 135) rfl

theorem code_136 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[136]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 49],
          srcs := [PTX.Opnd.reg 48] } } :=
  codeSlice_at shardCode_ok (i := 136) rfl

theorem code_137 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[137]? = some
    { guard := some (49, false), op := PTX.Op.bra 141 false } :=
  codeSlice_at shardCode_ok (i := 137) rfl

theorem code_138 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[138]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1697],
          srcs := [PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 138) rfl

theorem code_139 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[139]? = some
    { guard := none, op := PTX.Op.mbarInit 1069 0 (PTX.Opnd.reg 1697) } :=
  codeSlice_at shardCode_ok (i := 139) rfl

theorem code_140 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[140]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 200 (PTX.Opnd.reg 1697) } :=
  codeSlice_at shardCode_ok (i := 140) rfl

theorem code_141 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[141]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1698, some 50], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 141) rfl

theorem code_142 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[142]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 51],
          srcs := [PTX.Opnd.reg 50] } } :=
  codeSlice_at shardCode_ok (i := 142) rfl

theorem code_143 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[143]? = some
    { guard := some (51, false), op := PTX.Op.bra 147 false } :=
  codeSlice_at shardCode_ok (i := 143) rfl

theorem code_144 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[144]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1699],
          srcs := [PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 144) rfl

theorem code_145 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[145]? = some
    { guard := none, op := PTX.Op.mbarInit 2390 0 (PTX.Opnd.reg 1699) } :=
  codeSlice_at shardCode_ok (i := 145) rfl

theorem code_146 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[146]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 216 (PTX.Opnd.reg 1699) } :=
  codeSlice_at shardCode_ok (i := 146) rfl

theorem code_147 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[147]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1070], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 320] } } :=
  codeSlice_at shardCode_ok (i := 147) rfl

theorem code_148 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[148]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 52], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 148) rfl

theorem code_149 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[149]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6497], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 224] } } :=
  codeSlice_at shardCode_ok (i := 149) rfl

theorem code_150 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[150]? = some
    { guard := some (52, false), op := PTX.Op.bra 163 false } :=
  codeSlice_at shardCode_ok (i := 150) rfl

theorem code_151 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[151]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1700, some 53], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 151) rfl

theorem code_152 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[152]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 54],
          srcs := [PTX.Opnd.reg 53] } } :=
  codeSlice_at shardCode_ok (i := 152) rfl

theorem code_153 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[153]? = some
    { guard := some (54, false), op := PTX.Op.bra 157 false } :=
  codeSlice_at shardCode_ok (i := 153) rfl

theorem code_154 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[154]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1701],
          srcs := [PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 154) rfl

theorem code_155 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[155]? = some
    { guard := none, op := PTX.Op.mbarInit 6497 0 (PTX.Opnd.reg 1701) } :=
  codeSlice_at shardCode_ok (i := 155) rfl

theorem code_156 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[156]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 232 (PTX.Opnd.reg 1701) } :=
  codeSlice_at shardCode_ok (i := 156) rfl

theorem code_157 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[157]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1702, some 55], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 157) rfl

theorem code_158 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[158]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 56],
          srcs := [PTX.Opnd.reg 55] } } :=
  codeSlice_at shardCode_ok (i := 158) rfl

theorem code_159 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[159]? = some
    { guard := some (56, false), op := PTX.Op.bra 163 false } :=
  codeSlice_at shardCode_ok (i := 159) rfl

theorem code_160 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[160]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1703],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 160) rfl

theorem code_161 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[161]? = some
    { guard := none, op := PTX.Op.mbarInit 1070 0 (PTX.Opnd.reg 1703) } :=
  codeSlice_at shardCode_ok (i := 161) rfl

theorem code_162 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[162]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 328 (PTX.Opnd.reg 1703) } :=
  codeSlice_at shardCode_ok (i := 162) rfl

theorem code_163 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[163]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 57], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 163) rfl

theorem code_164 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[164]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1071], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 336] } } :=
  codeSlice_at shardCode_ok (i := 164) rfl

theorem code_165 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[165]? = some
    { guard := some (57, false), op := PTX.Op.bra 172 false } :=
  codeSlice_at shardCode_ok (i := 165) rfl

theorem code_166 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[166]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1704, some 58], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 166) rfl

theorem code_167 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[167]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 59],
          srcs := [PTX.Opnd.reg 58] } } :=
  codeSlice_at shardCode_ok (i := 167) rfl

theorem code_168 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[168]? = some
    { guard := some (59, false), op := PTX.Op.bra 172 false } :=
  codeSlice_at shardCode_ok (i := 168) rfl

theorem code_169 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[169]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1705],
          srcs := [PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 169) rfl

theorem code_170 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[170]? = some
    { guard := none, op := PTX.Op.mbarInit 1071 0 (PTX.Opnd.reg 1705) } :=
  codeSlice_at shardCode_ok (i := 170) rfl

theorem code_171 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[171]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 344 (PTX.Opnd.reg 1705) } :=
  codeSlice_at shardCode_ok (i := 171) rfl

theorem code_172 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[172]? = some
    { guard := none, op := PTX.Op.fenceMbarInit } :=
  codeSlice_at shardCode_ok (i := 172) rfl

theorem code_173 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[173]? = some
    { guard := none, op := PTX.Op.barSync (PTX.Opnd.imm 0) true } :=
  codeSlice_at shardCode_ok (i := 173) rfl

theorem code_174 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[174]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 1072],
          srcs :=
            [PTX.Opnd.sreg { name := PTX.SRegName.ctaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 174) rfl

theorem code_175 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[175]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1706], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm (-2)] } } :=
  codeSlice_at shardCode_ok (i := 175) rfl

theorem code_176 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[176]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 60], srcs := [PTX.Opnd.reg 1706, PTX.Opnd.imm 14] } } :=
  codeSlice_at shardCode_ok (i := 176) rfl

theorem code_177 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[177]? = some
    { guard := some (60, false), op := PTX.Op.bra 1901 false } :=
  codeSlice_at shardCode_ok (i := 177) rfl

theorem code_178 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[178]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
                16gmemalign16o1i64div8_0_param_19" false, off := 0 }, dsts := [some 7170],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 178) rfl

theorem code_179 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[179]? = some
    { guard := none, op := PTX.Op.setMaxReg false 80 } :=
  codeSlice_at shardCode_ok (i := 179) rfl

theorem code_180 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[180]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 1073],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.laneid, dim := none }] } } :=
  codeSlice_at shardCode_ok (i := 180) rfl

theorem code_181 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[181]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 61],
          srcs := [PTX.Opnd.reg 1073, PTX.Opnd.reg 7170] } } :=
  codeSlice_at shardCode_ok (i := 181) rfl

theorem code_182 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[182]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7159],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 182) rfl

theorem code_183 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[183]? = some
    { guard := some (61, false), op := PTX.Op.bra 187 false } :=
  codeSlice_at shardCode_ok (i := 183) rfl

theorem code_184 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[184]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 7510], srcs := [PTX.Opnd.reg 1073, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 184) rfl

theorem code_185 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[185]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7511], srcs := [PTX.Opnd.reg 7506, PTX.Opnd.reg 7510] } } :=
  codeSlice_at shardCode_ok (i := 185) rfl

theorem code_186 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[186]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7511 64, off := 0 }, dsts := [some 7159], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 186) rfl

theorem code_187 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[187]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.down),
          ty := some (PTX.DType.int (PTX.IType.b) 32), dsts := [some 1707],
          srcs := [PTX.Opnd.reg 7159, PTX.Opnd.imm 1, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 187) rfl

theorem code_188 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[188]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1074], srcs := [PTX.Opnd.reg 1707, PTX.Opnd.reg 7159] } } :=
  codeSlice_at shardCode_ok (i := 188) rfl

theorem code_189 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[189]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 62],
          srcs := [PTX.Opnd.reg 1073, PTX.Opnd.reg 7170] } } :=
  codeSlice_at shardCode_ok (i := 189) rfl

theorem code_190 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[190]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 63], srcs := [PTX.Opnd.reg 1073, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 190) rfl

theorem code_191 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[191]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 3],
          srcs := [PTX.Opnd.reg 63, PTX.Opnd.reg 62] } } :=
  codeSlice_at shardCode_ok (i := 191) rfl

theorem code_192 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[192]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7162],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 192) rfl

theorem code_193 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[193]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 64],
          srcs := [PTX.Opnd.reg 3] } } :=
  codeSlice_at shardCode_ok (i := 193) rfl

theorem code_194 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[194]? = some
    { guard := some (64, false), op := PTX.Op.bra 205 false } :=
  codeSlice_at shardCode_ok (i := 194) rfl

theorem code_195 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[195]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1708], srcs := [PTX.Opnd.reg 1074, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 195) rfl

theorem code_196 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[196]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1709], srcs := [PTX.Opnd.reg 1708, PTX.Opnd.imm 24] } } :=
  codeSlice_at shardCode_ok (i := 196) rfl

theorem code_197 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[197]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1710], srcs := [PTX.Opnd.reg 1074, PTX.Opnd.reg 1709] } } :=
  codeSlice_at shardCode_ok (i := 197) rfl

theorem code_198 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[198]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1711], srcs := [PTX.Opnd.reg 1710, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 198) rfl

theorem code_199 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[199]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1712], srcs := [PTX.Opnd.reg 1710, PTX.Opnd.imm (-256)] } } :=
  codeSlice_at shardCode_ok (i := 199) rfl

theorem code_200 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[200]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 65],
          srcs := [PTX.Opnd.reg 1074, PTX.Opnd.reg 1712] } } :=
  codeSlice_at shardCode_ok (i := 200) rfl

theorem code_201 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[201]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 66],
          srcs := [PTX.Opnd.reg 1074, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 201) rfl

theorem code_202 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[202]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 67],
          srcs := [PTX.Opnd.reg 66, PTX.Opnd.reg 65] } } :=
  codeSlice_at shardCode_ok (i := 202) rfl

theorem code_203 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[203]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1713], srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 67] } } :=
  codeSlice_at shardCode_ok (i := 203) rfl

theorem code_204 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[204]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7162], srcs := [PTX.Opnd.reg 1711, PTX.Opnd.reg 1713] } } :=
  codeSlice_at shardCode_ok (i := 204) rfl

theorem code_205 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[205]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
                16gmemalign16o1i64div8_0_param_17" false, off := 0 }, dsts := [some 7136],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 205) rfl

theorem code_206 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[206]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1714], srcs := [PTX.Opnd.reg 7162, PTX.Opnd.imm 1, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 206) rfl

theorem code_207 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[207]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 68], srcs := [PTX.Opnd.reg 1073, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 207) rfl

theorem code_208 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[208]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1715],
          srcs := [PTX.Opnd.imm 0, PTX.Opnd.reg 1714, PTX.Opnd.reg 68] } } :=
  codeSlice_at shardCode_ok (i := 208) rfl

theorem code_209 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[209]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1716], srcs := [PTX.Opnd.reg 1715, PTX.Opnd.reg 7162] } } :=
  codeSlice_at shardCode_ok (i := 209) rfl

theorem code_210 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[210]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1717], srcs := [PTX.Opnd.reg 1716, PTX.Opnd.imm 2, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 210) rfl

theorem code_211 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[211]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 69], srcs := [PTX.Opnd.reg 1073, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 211) rfl

theorem code_212 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[212]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1718],
          srcs := [PTX.Opnd.reg 1717, PTX.Opnd.imm 0, PTX.Opnd.reg 69] } } :=
  codeSlice_at shardCode_ok (i := 212) rfl

theorem code_213 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[213]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1719], srcs := [PTX.Opnd.reg 1716, PTX.Opnd.reg 1718] } } :=
  codeSlice_at shardCode_ok (i := 213) rfl

theorem code_214 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[214]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1720], srcs := [PTX.Opnd.reg 1719, PTX.Opnd.imm 4, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 214) rfl

theorem code_215 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[215]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 70], srcs := [PTX.Opnd.reg 1073, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 215) rfl

theorem code_216 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[216]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1721],
          srcs := [PTX.Opnd.reg 1720, PTX.Opnd.imm 0, PTX.Opnd.reg 70] } } :=
  codeSlice_at shardCode_ok (i := 216) rfl

theorem code_217 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[217]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1722], srcs := [PTX.Opnd.reg 1719, PTX.Opnd.reg 1721] } } :=
  codeSlice_at shardCode_ok (i := 217) rfl

theorem code_218 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[218]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1723], srcs := [PTX.Opnd.reg 1722, PTX.Opnd.imm 8, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 218) rfl

theorem code_219 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[219]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 71], srcs := [PTX.Opnd.reg 1073, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 219) rfl

theorem code_220 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[220]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1724],
          srcs := [PTX.Opnd.reg 1723, PTX.Opnd.imm 0, PTX.Opnd.reg 71] } } :=
  codeSlice_at shardCode_ok (i := 220) rfl

theorem code_221 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[221]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1725], srcs := [PTX.Opnd.reg 1722, PTX.Opnd.reg 1724] } } :=
  codeSlice_at shardCode_ok (i := 221) rfl

theorem code_222 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[222]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1726], srcs := [PTX.Opnd.reg 1725, PTX.Opnd.imm 16, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 222) rfl

theorem code_223 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[223]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 72], srcs := [PTX.Opnd.reg 1073, PTX.Opnd.imm 15] } } :=
  codeSlice_at shardCode_ok (i := 223) rfl

theorem code_224 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[224]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1727],
          srcs := [PTX.Opnd.reg 1726, PTX.Opnd.imm 0, PTX.Opnd.reg 72] } } :=
  codeSlice_at shardCode_ok (i := 224) rfl

theorem code_225 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[225]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7163], srcs := [PTX.Opnd.reg 1725, PTX.Opnd.reg 1727] } } :=
  codeSlice_at shardCode_ok (i := 225) rfl

theorem code_226 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[226]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 7164], srcs := [PTX.Opnd.reg 7163, PTX.Opnd.imm 31, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 226) rfl

theorem code_227 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[227]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7166], srcs := [PTX.Opnd.reg 7164, PTX.Opnd.reg 7136] } } :=
  codeSlice_at shardCode_ok (i := 227) rfl

theorem code_228 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[228]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 73],
          srcs := [PTX.Opnd.reg 7166, PTX.Opnd.reg 1072] } } :=
  codeSlice_at shardCode_ok (i := 228) rfl

theorem code_229 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[229]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7165],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 229) rfl

theorem code_230 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[230]? = some
    { guard := some (73, false), op := PTX.Op.bra 288 false } :=
  codeSlice_at shardCode_ok (i := 230) rfl

theorem code_231 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[231]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1075], srcs := [PTX.Opnd.reg 1072, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 231) rfl

theorem code_232 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[232]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7165],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 232) rfl

theorem code_233 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[233]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7160],
          srcs := [PTX.Opnd.reg 7166] } } :=
  codeSlice_at shardCode_ok (i := 233) rfl

theorem code_234 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[234]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1076], srcs := [PTX.Opnd.reg 7165, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 234) rfl

theorem code_235 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[235]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ge) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 74],
          srcs := [PTX.Opnd.reg 1076, PTX.Opnd.reg 7170] } } :=
  codeSlice_at shardCode_ok (i := 235) rfl

theorem code_236 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[236]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.min false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7165], srcs := [PTX.Opnd.reg 1076, PTX.Opnd.reg 7170] } } :=
  codeSlice_at shardCode_ok (i := 236) rfl

theorem code_237 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[237]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7166],
          srcs := [PTX.Opnd.reg 1075] } } :=
  codeSlice_at shardCode_ok (i := 237) rfl

theorem code_238 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[238]? = some
    { guard := some (74, false), op := PTX.Op.bra 285 false } :=
  codeSlice_at shardCode_ok (i := 238) rfl

theorem code_239 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[239]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1077], srcs := [PTX.Opnd.reg 1076, PTX.Opnd.reg 1073] } } :=
  codeSlice_at shardCode_ok (i := 239) rfl

theorem code_240 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[240]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 75],
          srcs := [PTX.Opnd.reg 1077, PTX.Opnd.reg 7170] } } :=
  codeSlice_at shardCode_ok (i := 240) rfl

theorem code_241 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[241]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7161],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 241) rfl

theorem code_242 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[242]? = some
    { guard := some (75, false), op := PTX.Op.bra 246 false } :=
  codeSlice_at shardCode_ok (i := 242) rfl

theorem code_243 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[243]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 7512], srcs := [PTX.Opnd.reg 1077, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 243) rfl

theorem code_244 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[244]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7513], srcs := [PTX.Opnd.reg 7506, PTX.Opnd.reg 7512] } } :=
  codeSlice_at shardCode_ok (i := 244) rfl

theorem code_245 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[245]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7513 64, off := 0 }, dsts := [some 7161], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 245) rfl

theorem code_246 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[246]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 76], srcs := [PTX.Opnd.reg 1073, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 246) rfl

theorem code_247 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[247]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.down),
          ty := some (PTX.DType.int (PTX.IType.b) 32), dsts := [some 1728],
          srcs := [PTX.Opnd.reg 7161, PTX.Opnd.imm 1, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 247) rfl

theorem code_248 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[248]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1078], srcs := [PTX.Opnd.reg 1728, PTX.Opnd.reg 7161] } } :=
  codeSlice_at shardCode_ok (i := 248) rfl

theorem code_249 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[249]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ge) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 77],
          srcs := [PTX.Opnd.reg 1077, PTX.Opnd.reg 7170] } } :=
  codeSlice_at shardCode_ok (i := 249) rfl

theorem code_250 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[250]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7162],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 250) rfl

theorem code_251 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[251]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.pred, sat := false, dsts := [some 78],
          srcs := [PTX.Opnd.reg 76, PTX.Opnd.reg 77] } } :=
  codeSlice_at shardCode_ok (i := 251) rfl

theorem code_252 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[252]? = some
    { guard := some (78, false), op := PTX.Op.bra 263 false } :=
  codeSlice_at shardCode_ok (i := 252) rfl

theorem code_253 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[253]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1729], srcs := [PTX.Opnd.reg 1078, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 253) rfl

theorem code_254 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[254]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1730], srcs := [PTX.Opnd.reg 1729, PTX.Opnd.imm 24] } } :=
  codeSlice_at shardCode_ok (i := 254) rfl

theorem code_255 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[255]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1731], srcs := [PTX.Opnd.reg 1078, PTX.Opnd.reg 1730] } } :=
  codeSlice_at shardCode_ok (i := 255) rfl

theorem code_256 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[256]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1732], srcs := [PTX.Opnd.reg 1731, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 256) rfl

theorem code_257 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[257]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1733], srcs := [PTX.Opnd.reg 1731, PTX.Opnd.imm (-256)] } } :=
  codeSlice_at shardCode_ok (i := 257) rfl

theorem code_258 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[258]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 79],
          srcs := [PTX.Opnd.reg 1078, PTX.Opnd.reg 1733] } } :=
  codeSlice_at shardCode_ok (i := 258) rfl

theorem code_259 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[259]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 80],
          srcs := [PTX.Opnd.reg 1078, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 259) rfl

theorem code_260 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[260]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 81],
          srcs := [PTX.Opnd.reg 80, PTX.Opnd.reg 79] } } :=
  codeSlice_at shardCode_ok (i := 260) rfl

theorem code_261 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[261]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1734], srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 81] } } :=
  codeSlice_at shardCode_ok (i := 261) rfl

theorem code_262 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[262]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7162], srcs := [PTX.Opnd.reg 1732, PTX.Opnd.reg 1734] } } :=
  codeSlice_at shardCode_ok (i := 262) rfl

theorem code_263 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[263]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 82], srcs := [PTX.Opnd.reg 1073, PTX.Opnd.imm 15] } } :=
  codeSlice_at shardCode_ok (i := 263) rfl

theorem code_264 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[264]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 83], srcs := [PTX.Opnd.reg 1073, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 264) rfl

theorem code_265 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[265]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 84], srcs := [PTX.Opnd.reg 1073, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 265) rfl

theorem code_266 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[266]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 85], srcs := [PTX.Opnd.reg 1073, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 266) rfl

theorem code_267 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[267]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 86], srcs := [PTX.Opnd.reg 1073, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 267) rfl

theorem code_268 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[268]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1735], srcs := [PTX.Opnd.reg 7162, PTX.Opnd.imm 1, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 268) rfl

theorem code_269 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[269]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1736],
          srcs := [PTX.Opnd.imm 0, PTX.Opnd.reg 1735, PTX.Opnd.reg 86] } } :=
  codeSlice_at shardCode_ok (i := 269) rfl

theorem code_270 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[270]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1737], srcs := [PTX.Opnd.reg 1736, PTX.Opnd.reg 7162] } } :=
  codeSlice_at shardCode_ok (i := 270) rfl

theorem code_271 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[271]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1738], srcs := [PTX.Opnd.reg 1737, PTX.Opnd.imm 2, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 271) rfl

theorem code_272 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[272]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1739],
          srcs := [PTX.Opnd.reg 1738, PTX.Opnd.imm 0, PTX.Opnd.reg 85] } } :=
  codeSlice_at shardCode_ok (i := 272) rfl

theorem code_273 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[273]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1740], srcs := [PTX.Opnd.reg 1737, PTX.Opnd.reg 1739] } } :=
  codeSlice_at shardCode_ok (i := 273) rfl

theorem code_274 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[274]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1741], srcs := [PTX.Opnd.reg 1740, PTX.Opnd.imm 4, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 274) rfl

theorem code_275 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[275]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1742],
          srcs := [PTX.Opnd.reg 1741, PTX.Opnd.imm 0, PTX.Opnd.reg 84] } } :=
  codeSlice_at shardCode_ok (i := 275) rfl

theorem code_276 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[276]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1743], srcs := [PTX.Opnd.reg 1740, PTX.Opnd.reg 1742] } } :=
  codeSlice_at shardCode_ok (i := 276) rfl

theorem code_277 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[277]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1744], srcs := [PTX.Opnd.reg 1743, PTX.Opnd.imm 8, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 277) rfl

theorem code_278 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[278]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1745],
          srcs := [PTX.Opnd.reg 1744, PTX.Opnd.imm 0, PTX.Opnd.reg 83] } } :=
  codeSlice_at shardCode_ok (i := 278) rfl

theorem code_279 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[279]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1746], srcs := [PTX.Opnd.reg 1743, PTX.Opnd.reg 1745] } } :=
  codeSlice_at shardCode_ok (i := 279) rfl

theorem code_280 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[280]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1747], srcs := [PTX.Opnd.reg 1746, PTX.Opnd.imm 16, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 280) rfl

theorem code_281 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[281]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1748],
          srcs := [PTX.Opnd.reg 1747, PTX.Opnd.imm 0, PTX.Opnd.reg 82] } } :=
  codeSlice_at shardCode_ok (i := 281) rfl

theorem code_282 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[282]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7163], srcs := [PTX.Opnd.reg 1746, PTX.Opnd.reg 1748] } } :=
  codeSlice_at shardCode_ok (i := 282) rfl

theorem code_283 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[283]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 7164], srcs := [PTX.Opnd.reg 7163, PTX.Opnd.imm 31, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 283) rfl

theorem code_284 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[284]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7166],
          srcs := [PTX.Opnd.reg 7164, PTX.Opnd.reg 7136, PTX.Opnd.reg 7160] } } :=
  codeSlice_at shardCode_ok (i := 284) rfl

theorem code_285 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[285]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.le) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 87],
          srcs := [PTX.Opnd.reg 7166, PTX.Opnd.reg 1072] } } :=
  codeSlice_at shardCode_ok (i := 285) rfl

theorem code_286 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[286]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7160],
          srcs := [PTX.Opnd.reg 7166] } } :=
  codeSlice_at shardCode_ok (i := 286) rfl

theorem code_287 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[287]? = some
    { guard := some (87, false), op := PTX.Op.bra 234 false } :=
  codeSlice_at shardCode_ok (i := 287) rfl

theorem code_288 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[288]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ge) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 88],
          srcs := [PTX.Opnd.reg 7165, PTX.Opnd.reg 7170] } } :=
  codeSlice_at shardCode_ok (i := 288) rfl

theorem code_289 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[289]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 771],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 289) rfl

theorem code_290 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[290]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7168],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 290) rfl

theorem code_291 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[291]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7169],
          srcs := [PTX.Opnd.reg 7168] } } :=
  codeSlice_at shardCode_ok (i := 291) rfl

theorem code_292 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[292]? = some
    { guard := some (88, false), op := PTX.Op.bra 355 false } :=
  codeSlice_at shardCode_ok (i := 292) rfl

theorem code_293 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[293]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1749], srcs := [PTX.Opnd.reg 7164, PTX.Opnd.reg 7136] } } :=
  codeSlice_at shardCode_ok (i := 293) rfl

theorem code_294 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[294]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1079], srcs := [PTX.Opnd.reg 7166, PTX.Opnd.reg 1749] } } :=
  codeSlice_at shardCode_ok (i := 294) rfl

theorem code_295 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[295]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1750],
          srcs := [PTX.Opnd.reg 7163, PTX.Opnd.reg 7136, PTX.Opnd.reg 1079] } } :=
  codeSlice_at shardCode_ok (i := 295) rfl

theorem code_296 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[296]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.le) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 89],
          srcs := [PTX.Opnd.reg 1750, PTX.Opnd.reg 1072] } } :=
  codeSlice_at shardCode_ok (i := 296) rfl

theorem code_297 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[297]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.vote (PTX.VoteMode.ballot) false,
          ty := some (PTX.DType.int (PTX.IType.b) 32), dsts := [some 1751],
          srcs := [PTX.Opnd.reg 89], mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 297) rfl

theorem code_298 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[298]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.popc, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1080], srcs := [PTX.Opnd.reg 1751] } } :=
  codeSlice_at shardCode_ok (i := 298) rfl

theorem code_299 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[299]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7170], srcs := [PTX.Opnd.reg 1080, PTX.Opnd.reg 7165] } } :=
  codeSlice_at shardCode_ok (i := 299) rfl

theorem code_300 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[300]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 90], srcs := [PTX.Opnd.reg 1751, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 300) rfl

theorem code_301 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[301]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7167],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 301) rfl

theorem code_302 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[302]? = some
    { guard := some (90, false), op := PTX.Op.bra 306 false } :=
  codeSlice_at shardCode_ok (i := 302) rfl

theorem code_303 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[303]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1752], srcs := [PTX.Opnd.reg 1080, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 303) rfl

theorem code_304 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[304]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1753], srcs := [PTX.Opnd.reg 7163, PTX.Opnd.reg 1752, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 304) rfl

theorem code_305 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[305]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7167], srcs := [PTX.Opnd.reg 1753, PTX.Opnd.reg 7136] } } :=
  codeSlice_at shardCode_ok (i := 305) rfl

theorem code_306 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[306]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
                16gmemalign16o1i64div8_0_param_22" false, off := 0 }, dsts := [some 7154],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 306) rfl

theorem code_307 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[307]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorptrbf\
                16gmemalign16o1i64div8_0_param_19" false, off := 0 }, dsts := [some 7144],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 307) rfl

theorem code_308 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[308]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1754], srcs := [PTX.Opnd.reg 7162, PTX.Opnd.reg 1080, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 308) rfl

theorem code_309 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[309]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1755], srcs := [PTX.Opnd.reg 1079, PTX.Opnd.reg 7167] } } :=
  codeSlice_at shardCode_ok (i := 309) rfl

theorem code_310 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[310]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1756], srcs := [PTX.Opnd.reg 1072, PTX.Opnd.reg 1755] } } :=
  codeSlice_at shardCode_ok (i := 310) rfl

theorem code_311 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[311]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1757], srcs := [PTX.Opnd.reg 1754, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 311) rfl

theorem code_312 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[312]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1758], srcs := [PTX.Opnd.reg 1757, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 312) rfl

theorem code_313 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[313]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 91],
          srcs := [PTX.Opnd.reg 1758, PTX.Opnd.reg 7154] } } :=
  codeSlice_at shardCode_ok (i := 313) rfl

theorem code_314 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[314]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1759], srcs := [PTX.Opnd.reg 1757, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 314) rfl

theorem code_315 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[315]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 92],
          srcs := [PTX.Opnd.reg 1759, PTX.Opnd.reg 7154] } } :=
  codeSlice_at shardCode_ok (i := 315) rfl

theorem code_316 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[316]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1760], srcs := [PTX.Opnd.reg 1757, PTX.Opnd.imm 5] } } :=
  codeSlice_at shardCode_ok (i := 316) rfl

theorem code_317 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[317]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 93],
          srcs := [PTX.Opnd.reg 1760, PTX.Opnd.reg 7154] } } :=
  codeSlice_at shardCode_ok (i := 317) rfl

theorem code_318 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[318]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1761], srcs := [PTX.Opnd.reg 1757, PTX.Opnd.imm 6] } } :=
  codeSlice_at shardCode_ok (i := 318) rfl

theorem code_319 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[319]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 94],
          srcs := [PTX.Opnd.reg 1761, PTX.Opnd.reg 7154] } } :=
  codeSlice_at shardCode_ok (i := 319) rfl

theorem code_320 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[320]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1762], srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 2, PTX.Opnd.reg 94] } } :=
  codeSlice_at shardCode_ok (i := 320) rfl

theorem code_321 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[321]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1763],
          srcs := [PTX.Opnd.reg 1762, PTX.Opnd.imm 4, PTX.Opnd.reg 93] } } :=
  codeSlice_at shardCode_ok (i := 321) rfl

theorem code_322 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[322]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1764],
          srcs := [PTX.Opnd.reg 1763, PTX.Opnd.imm 8, PTX.Opnd.reg 92] } } :=
  codeSlice_at shardCode_ok (i := 322) rfl

theorem code_323 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[323]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1765],
          srcs := [PTX.Opnd.reg 1764, PTX.Opnd.imm 16, PTX.Opnd.reg 91] } } :=
  codeSlice_at shardCode_ok (i := 323) rfl

theorem code_324 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[324]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.min false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1766], srcs := [PTX.Opnd.reg 1765, PTX.Opnd.reg 7136] } } :=
  codeSlice_at shardCode_ok (i := 324) rfl

theorem code_325 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[325]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1767], srcs := [PTX.Opnd.reg 1766, PTX.Opnd.reg 1754] } } :=
  codeSlice_at shardCode_ok (i := 325) rfl

theorem code_326 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[326]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.div, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1768], srcs := [PTX.Opnd.reg 1756, PTX.Opnd.reg 1767] } } :=
  codeSlice_at shardCode_ok (i := 326) rfl

theorem code_327 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[327]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1769], srcs := [PTX.Opnd.reg 1767, PTX.Opnd.reg 1768] } } :=
  codeSlice_at shardCode_ok (i := 327) rfl

theorem code_328 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[328]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 95],
          srcs := [PTX.Opnd.reg 1756, PTX.Opnd.reg 1769] } } :=
  codeSlice_at shardCode_ok (i := 328) rfl

theorem code_329 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[329]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1770], srcs := [PTX.Opnd.reg 1767, PTX.Opnd.reg 1756] } } :=
  codeSlice_at shardCode_ok (i := 329) rfl

theorem code_330 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[330]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 96], srcs := [PTX.Opnd.reg 1770, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 330) rfl

theorem code_331 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[331]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 97],
          srcs := [PTX.Opnd.reg 95, PTX.Opnd.reg 96] } } :=
  codeSlice_at shardCode_ok (i := 331) rfl

theorem code_332 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[332]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1771],
          srcs := [PTX.Opnd.imm (-1), PTX.Opnd.imm 0, PTX.Opnd.reg 97] } } :=
  codeSlice_at shardCode_ok (i := 332) rfl

theorem code_333 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[333]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1772], srcs := [PTX.Opnd.reg 1768, PTX.Opnd.reg 1771] } } :=
  codeSlice_at shardCode_ok (i := 333) rfl

theorem code_334 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[334]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1773], srcs := [PTX.Opnd.reg 1772, PTX.Opnd.reg 1767] } } :=
  codeSlice_at shardCode_ok (i := 334) rfl

theorem code_335 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[335]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1774], srcs := [PTX.Opnd.reg 1756, PTX.Opnd.reg 1773] } } :=
  codeSlice_at shardCode_ok (i := 335) rfl

theorem code_336 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[336]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1775], srcs := [PTX.Opnd.reg 1772, PTX.Opnd.reg 1766] } } :=
  codeSlice_at shardCode_ok (i := 336) rfl

theorem code_337 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[337]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1776], srcs := [PTX.Opnd.reg 1775, PTX.Opnd.reg 1766] } } :=
  codeSlice_at shardCode_ok (i := 337) rfl

theorem code_338 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[338]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 98],
          srcs := [PTX.Opnd.reg 1776, PTX.Opnd.reg 7136] } } :=
  codeSlice_at shardCode_ok (i := 338) rfl

theorem code_339 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[339]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1777], srcs := [PTX.Opnd.reg 7136, PTX.Opnd.reg 1775] } } :=
  codeSlice_at shardCode_ok (i := 339) rfl

theorem code_340 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[340]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1778],
          srcs := [PTX.Opnd.reg 1777, PTX.Opnd.reg 1766, PTX.Opnd.reg 98] } } :=
  codeSlice_at shardCode_ok (i := 340) rfl

theorem code_341 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[341]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.div, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1779], srcs := [PTX.Opnd.reg 1774, PTX.Opnd.reg 1778] } } :=
  codeSlice_at shardCode_ok (i := 341) rfl

theorem code_342 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[342]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1780], srcs := [PTX.Opnd.reg 1778, PTX.Opnd.reg 1779] } } :=
  codeSlice_at shardCode_ok (i := 342) rfl

theorem code_343 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[343]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 99],
          srcs := [PTX.Opnd.reg 1774, PTX.Opnd.reg 1780] } } :=
  codeSlice_at shardCode_ok (i := 343) rfl

theorem code_344 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[344]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1781], srcs := [PTX.Opnd.reg 1778, PTX.Opnd.reg 1774] } } :=
  codeSlice_at shardCode_ok (i := 344) rfl

theorem code_345 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[345]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 100], srcs := [PTX.Opnd.reg 1781, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 345) rfl

theorem code_346 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[346]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 101],
          srcs := [PTX.Opnd.reg 99, PTX.Opnd.reg 100] } } :=
  codeSlice_at shardCode_ok (i := 346) rfl

theorem code_347 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[347]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1782],
          srcs := [PTX.Opnd.imm (-1), PTX.Opnd.imm 0, PTX.Opnd.reg 101] } } :=
  codeSlice_at shardCode_ok (i := 347) rfl

theorem code_348 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[348]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1783], srcs := [PTX.Opnd.reg 1779, PTX.Opnd.reg 1782] } } :=
  codeSlice_at shardCode_ok (i := 348) rfl

theorem code_349 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[349]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1784], srcs := [PTX.Opnd.reg 1783, PTX.Opnd.reg 1778] } } :=
  codeSlice_at shardCode_ok (i := 349) rfl

theorem code_350 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[350]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1785], srcs := [PTX.Opnd.reg 1774, PTX.Opnd.reg 1775] } } :=
  codeSlice_at shardCode_ok (i := 350) rfl

theorem code_351 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[351]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7169], srcs := [PTX.Opnd.reg 1785, PTX.Opnd.reg 1784] } } :=
  codeSlice_at shardCode_ok (i := 351) rfl

theorem code_352 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[352]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1786], srcs := [PTX.Opnd.reg 1783] } } :=
  codeSlice_at shardCode_ok (i := 352) rfl

theorem code_353 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[353]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7168], srcs := [PTX.Opnd.reg 1754, PTX.Opnd.reg 1786] } } :=
  codeSlice_at shardCode_ok (i := 353) rfl

theorem code_354 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[354]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 771],
          srcs := [PTX.Opnd.reg 7170, PTX.Opnd.reg 7144] } } :=
  codeSlice_at shardCode_ok (i := 354) rfl

theorem code_355 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[355]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 64, src := PTX.DType.int (PTX.IType.u) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 7296, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1663] } } :=
  codeSlice_at shardCode_ok (i := 355) rfl

theorem code_356 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[356]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1787], srcs := [PTX.Opnd.reg 1061, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 356) rfl

theorem code_357 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[357]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1081], srcs := [PTX.Opnd.reg 1787, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 357) rfl

theorem code_358 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[358]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1788], srcs := [PTX.Opnd.reg 1061, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 358) rfl

theorem code_359 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[359]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1082], srcs := [PTX.Opnd.reg 1788, PTX.Opnd.imm 56] } } :=
  codeSlice_at shardCode_ok (i := 359) rfl

theorem code_360 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[360]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1789], srcs := [PTX.Opnd.reg 1061, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 360) rfl

theorem code_361 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[361]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1790], srcs := [PTX.Opnd.reg 1789, PTX.Opnd.imm 1008] } } :=
  codeSlice_at shardCode_ok (i := 361) rfl

theorem code_362 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[362]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1791], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 1790] } } :=
  codeSlice_at shardCode_ok (i := 362) rfl

theorem code_363 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[363]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1792], srcs := [PTX.Opnd.reg 1791, PTX.Opnd.imm 68608] } } :=
  codeSlice_at shardCode_ok (i := 363) rfl

theorem code_364 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[364]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1793], srcs := [PTX.Opnd.reg 1792, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 364) rfl

theorem code_365 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[365]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1794], srcs := [PTX.Opnd.reg 1793, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 365) rfl

theorem code_366 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[366]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1083], srcs := [PTX.Opnd.reg 1794, PTX.Opnd.reg 1792] } } :=
  codeSlice_at shardCode_ok (i := 366) rfl

theorem code_367 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[367]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1795], srcs := [PTX.Opnd.reg 1791, PTX.Opnd.imm 69632] } } :=
  codeSlice_at shardCode_ok (i := 367) rfl

theorem code_368 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[368]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1796], srcs := [PTX.Opnd.reg 1795, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 368) rfl

theorem code_369 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[369]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1797], srcs := [PTX.Opnd.reg 1796, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 369) rfl

theorem code_370 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[370]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1084], srcs := [PTX.Opnd.reg 1797, PTX.Opnd.reg 1795] } } :=
  codeSlice_at shardCode_ok (i := 370) rfl

theorem code_371 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[371]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7179],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 371) rfl

theorem code_372 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[372]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7192],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 372) rfl

theorem code_373 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[373]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 102],
          srcs := [PTX.Opnd.reg 771] } } :=
  codeSlice_at shardCode_ok (i := 373) rfl

theorem code_374 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[374]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7180],
          srcs := [PTX.Opnd.reg 7192] } } :=
  codeSlice_at shardCode_ok (i := 374) rfl

theorem code_375 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[375]? = some
    { guard := some (102, false), op := PTX.Op.bra 1862 false } :=
  codeSlice_at shardCode_ok (i := 375) rfl

theorem code_376 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[376]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 32, src := PTX.DType.int (PTX.IType.u) 64, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 1798, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 7296] } } :=
  codeSlice_at shardCode_ok (i := 376) rfl

theorem code_377 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[377]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 103], srcs := [PTX.Opnd.reg 1798, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 377) rfl

theorem code_378 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[378]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.s) 64, src := PTX.DType.int (PTX.IType.s) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 7297, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 7170] } } :=
  codeSlice_at shardCode_ok (i := 378) rfl

theorem code_379 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[379]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 7514], srcs := [PTX.Opnd.reg 7170, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 379) rfl

theorem code_380 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[380]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7515], srcs := [PTX.Opnd.reg 7502, PTX.Opnd.reg 7514] } } :=
  codeSlice_at shardCode_ok (i := 380) rfl

theorem code_381 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[381]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7515 64, off := 0 }, dsts := [some 1799], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 381) rfl

theorem code_382 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[382]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7515 64, off := 4 }, dsts := [some 1800], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 382) rfl

theorem code_383 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[383]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1085], srcs := [PTX.Opnd.reg 1799, PTX.Opnd.reg 1800] } } :=
  codeSlice_at shardCode_ok (i := 383) rfl

theorem code_384 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[384]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7516], srcs := [PTX.Opnd.reg 7503, PTX.Opnd.reg 7514] } } :=
  codeSlice_at shardCode_ok (i := 384) rfl

theorem code_385 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[385]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7516 64, off := 0 }, dsts := [some 1086], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 385) rfl

theorem code_386 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[386]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1801], srcs := [PTX.Opnd.reg 7168, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 386) rfl

theorem code_387 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[387]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1087], srcs := [PTX.Opnd.reg 1799, PTX.Opnd.reg 1801] } } :=
  codeSlice_at shardCode_ok (i := 387) rfl

theorem code_388 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[388]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 16, dsts := [some 1059],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 388) rfl

theorem code_389 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[389]? = some
    { guard := some (103, false), op := PTX.Op.bra 402 false } :=
  codeSlice_at shardCode_ok (i := 389) rfl

theorem code_390 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[390]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 104], srcs := [PTX.Opnd.reg 1798, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 390) rfl

theorem code_391 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[391]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 16, dsts := [some 1059],
          srcs := [PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 391) rfl

theorem code_392 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[392]? = some
    { guard := some (104, false), op := PTX.Op.bra 402 false } :=
  codeSlice_at shardCode_ok (i := 392) rfl

theorem code_393 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[393]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 105], srcs := [PTX.Opnd.reg 1798, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 393) rfl

theorem code_394 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[394]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 16, dsts := [some 1059],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 394) rfl

theorem code_395 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[395]? = some
    { guard := some (105, false), op := PTX.Op.bra 402 false } :=
  codeSlice_at shardCode_ok (i := 395) rfl

theorem code_396 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[396]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7171],
          srcs := [PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 396) rfl

theorem code_397 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[397]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 16, dsts := [some 1059],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 397) rfl

theorem code_398 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[398]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7171], srcs := [PTX.Opnd.reg 7171, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 398) rfl

theorem code_399 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[399]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 16, sat := false,
          dsts := [some 1059], srcs := [PTX.Opnd.reg 1059, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 399) rfl

theorem code_400 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[400]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 106],
          srcs := [PTX.Opnd.reg 7171, PTX.Opnd.reg 1798] } } :=
  codeSlice_at shardCode_ok (i := 400) (by kernel_rfl)

theorem code_401 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[401]? = some
    { guard := some (106, false), op := PTX.Op.bra 398 false } :=
  codeSlice_at shardCode_ok (i := 401) (by kernel_rfl)

theorem code_402 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[402]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 32, src := PTX.DType.int (PTX.IType.u) 16, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 1802, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1059] } } :=
  codeSlice_at shardCode_ok (i := 402) (by kernel_rfl)

theorem code_403 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[403]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1803], srcs := [PTX.Opnd.reg 1802, PTX.Opnd.imm 255] } } :=
  codeSlice_at shardCode_ok (i := 403) (by kernel_rfl)

theorem code_404 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[404]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7517],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 404) (by kernel_rfl)

theorem code_405 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[405]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7518], srcs := [PTX.Opnd.reg 7517, PTX.Opnd.reg 1803] } } :=
  codeSlice_at shardCode_ok (i := 405) (by kernel_rfl)

theorem code_406 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[406]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7519], srcs := [PTX.Opnd.reg 7518, PTX.Opnd.reg 7296] } } :=
  codeSlice_at shardCode_ok (i := 406) (by kernel_rfl)

theorem code_407 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[407]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7298], srcs := [PTX.Opnd.reg 7519, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 407) (by kernel_rfl)

theorem code_408 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[408]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 64,
          sat := false, dsts := [some 107], srcs := [PTX.Opnd.reg 7298, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 408) (by kernel_rfl)

theorem code_409 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[409]? = some
    { guard := some (107, false), op := PTX.Op.bra 414 false } :=
  codeSlice_at shardCode_ok (i := 409) (by kernel_rfl)

theorem code_410 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[410]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 32, src := PTX.DType.int (PTX.IType.u) 64, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 1804, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 7298] } } :=
  codeSlice_at shardCode_ok (i := 410) (by kernel_rfl)

theorem code_411 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[411]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.div, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1805], srcs := [PTX.Opnd.reg 1804, PTX.Opnd.reg 1798] } } :=
  codeSlice_at shardCode_ok (i := 411) (by kernel_rfl)

theorem code_412 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[412]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 64, src := PTX.DType.int (PTX.IType.u) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 9534, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1805] } } :=
  codeSlice_at shardCode_ok (i := 412) (by kernel_rfl)

theorem code_413 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[413]? = some
    { guard := none, op := PTX.Op.bra 415 true } :=
  codeSlice_at shardCode_ok (i := 413) (by kernel_rfl)

theorem code_414 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[414]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.div, ty := PTX.DType.int (PTX.IType.u) 64, sat := false,
          dsts := [some 9534], srcs := [PTX.Opnd.reg 7298, PTX.Opnd.reg 7296] } } :=
  codeSlice_at shardCode_ok (i := 414) (by kernel_rfl)

theorem code_415 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[415]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.hi), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1806], srcs := [PTX.Opnd.reg 7169, PTX.Opnd.imm 715827883] } } :=
  codeSlice_at shardCode_ok (i := 415) (by kernel_rfl)

theorem code_416 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[416]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1807], srcs := [PTX.Opnd.reg 1806, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 416) (by kernel_rfl)

theorem code_417 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[417]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1808], srcs := [PTX.Opnd.reg 1806, PTX.Opnd.reg 1807] } } :=
  codeSlice_at shardCode_ok (i := 417) (by kernel_rfl)

theorem code_418 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[418]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7520], srcs := [PTX.Opnd.reg 9534, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 418) (by kernel_rfl)

theorem code_419 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[419]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 1042], srcs := [PTX.Opnd.reg 1059, PTX.Opnd.imm 255] } } :=
  codeSlice_at shardCode_ok (i := 419) (by kernel_rfl)

theorem code_420 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[420]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 16,
          sat := false, dsts := [some 108], srcs := [PTX.Opnd.reg 1042, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 420) (by kernel_rfl)

theorem code_421 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[421]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.max false, ty := PTX.DType.int (PTX.IType.u) 16, sat := false,
          dsts := [some 1043], srcs := [PTX.Opnd.reg 1042, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 421) (by kernel_rfl)

theorem code_422 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[422]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 16, sat := false,
          dsts := [some 1044], srcs := [PTX.Opnd.reg 1043, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 422) (by kernel_rfl)

theorem code_423 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[423]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7521], srcs := [PTX.Opnd.reg 7505, PTX.Opnd.reg 7297] } } :=
  codeSlice_at shardCode_ok (i := 423) (by kernel_rfl)

theorem code_424 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[424]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7522], srcs := [PTX.Opnd.reg 7521, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 424) (by kernel_rfl)

theorem code_425 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[425]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7299], srcs := [PTX.Opnd.reg 7504, PTX.Opnd.reg 7522] } } :=
  codeSlice_at shardCode_ok (i := 425) (by kernel_rfl)

theorem code_426 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[426]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 109], srcs := [PTX.Opnd.reg 7169, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 426) (by kernel_rfl)

theorem code_427 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[427]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1809], srcs := [PTX.Opnd.reg 1808, PTX.Opnd.imm 6] } } :=
  codeSlice_at shardCode_ok (i := 427) (by kernel_rfl)

theorem code_428 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[428]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 110],
          srcs := [PTX.Opnd.reg 7169, PTX.Opnd.reg 1809] } } :=
  codeSlice_at shardCode_ok (i := 428) (by kernel_rfl)

theorem code_429 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[429]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 111],
          srcs := [PTX.Opnd.reg 109, PTX.Opnd.reg 110] } } :=
  codeSlice_at shardCode_ok (i := 429) (by kernel_rfl)

theorem code_430 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[430]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1810],
          srcs := [PTX.Opnd.imm (-1), PTX.Opnd.imm 0, PTX.Opnd.reg 111] } } :=
  codeSlice_at shardCode_ok (i := 430) (by kernel_rfl)

theorem code_431 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[431]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1811], srcs := [PTX.Opnd.reg 1808, PTX.Opnd.reg 1810] } } :=
  codeSlice_at shardCode_ok (i := 431) (by kernel_rfl)

theorem code_432 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[432]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.s) 64, src := PTX.DType.int (PTX.IType.s) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 7523, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1811] } } :=
  codeSlice_at shardCode_ok (i := 432) (by kernel_rfl)

theorem code_433 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[433]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7524], srcs := [PTX.Opnd.reg 7494, PTX.Opnd.reg 7523] } } :=
  codeSlice_at shardCode_ok (i := 433) (by kernel_rfl)

theorem code_434 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[434]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7525], srcs := [PTX.Opnd.reg 7524, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 434) (by kernel_rfl)

theorem code_435 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[435]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7300], srcs := [PTX.Opnd.reg 7492, PTX.Opnd.reg 7525] } } :=
  codeSlice_at shardCode_ok (i := 435) (by kernel_rfl)

theorem code_436 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[436]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7526], srcs := [PTX.Opnd.reg 7498, PTX.Opnd.reg 7523] } } :=
  codeSlice_at shardCode_ok (i := 436) (by kernel_rfl)

theorem code_437 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[437]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7527], srcs := [PTX.Opnd.reg 7526, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 437) (by kernel_rfl)

theorem code_438 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[438]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7301], srcs := [PTX.Opnd.reg 7496, PTX.Opnd.reg 7527] } } :=
  codeSlice_at shardCode_ok (i := 438) (by kernel_rfl)

theorem code_439 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[439]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1812], srcs := [PTX.Opnd.reg 1086, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 439) (by kernel_rfl)

theorem code_440 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[440]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1813], srcs := [PTX.Opnd.reg 1812, PTX.Opnd.imm 25] } } :=
  codeSlice_at shardCode_ok (i := 440) (by kernel_rfl)

theorem code_441 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[441]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1814], srcs := [PTX.Opnd.reg 1086, PTX.Opnd.reg 1813] } } :=
  codeSlice_at shardCode_ok (i := 441) (by kernel_rfl)

theorem code_442 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[442]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1815], srcs := [PTX.Opnd.reg 1814, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 442) (by kernel_rfl)

theorem code_443 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[443]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1816], srcs := [PTX.Opnd.reg 1814, PTX.Opnd.imm (-128)] } } :=
  codeSlice_at shardCode_ok (i := 443) (by kernel_rfl)

theorem code_444 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[444]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 112],
          srcs := [PTX.Opnd.reg 1086, PTX.Opnd.reg 1816] } } :=
  codeSlice_at shardCode_ok (i := 444) (by kernel_rfl)

theorem code_445 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[445]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 113],
          srcs := [PTX.Opnd.reg 1086, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 445) (by kernel_rfl)

theorem code_446 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[446]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 114],
          srcs := [PTX.Opnd.reg 113, PTX.Opnd.reg 112] } } :=
  codeSlice_at shardCode_ok (i := 446) (by kernel_rfl)

theorem code_447 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[447]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1817],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 114] } } :=
  codeSlice_at shardCode_ok (i := 447) (by kernel_rfl)

theorem code_448 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[448]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1818], srcs := [PTX.Opnd.reg 1815, PTX.Opnd.reg 1817] } } :=
  codeSlice_at shardCode_ok (i := 448) (by kernel_rfl)

theorem code_449 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[449]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1819], srcs := [PTX.Opnd.reg 1801, PTX.Opnd.reg 1086] } } :=
  codeSlice_at shardCode_ok (i := 449) (by kernel_rfl)

theorem code_450 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[450]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1820], srcs := [PTX.Opnd.reg 1819, PTX.Opnd.reg 1085] } } :=
  codeSlice_at shardCode_ok (i := 450) (by kernel_rfl)

theorem code_451 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[451]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1821], srcs := [PTX.Opnd.reg 1820, PTX.Opnd.imm 256] } } :=
  codeSlice_at shardCode_ok (i := 451) (by kernel_rfl)

theorem code_452 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[452]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1822], srcs := [PTX.Opnd.reg 1821, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 452) (by kernel_rfl)

theorem code_453 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[453]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1823], srcs := [PTX.Opnd.reg 1822, PTX.Opnd.imm 25] } } :=
  codeSlice_at shardCode_ok (i := 453) (by kernel_rfl)

theorem code_454 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[454]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1824], srcs := [PTX.Opnd.reg 1821, PTX.Opnd.reg 1823] } } :=
  codeSlice_at shardCode_ok (i := 454) (by kernel_rfl)

theorem code_455 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[455]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1825], srcs := [PTX.Opnd.reg 1824, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 455) (by kernel_rfl)

theorem code_456 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[456]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1826], srcs := [PTX.Opnd.reg 1824, PTX.Opnd.imm (-128)] } } :=
  codeSlice_at shardCode_ok (i := 456) (by kernel_rfl)

theorem code_457 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[457]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 115],
          srcs := [PTX.Opnd.reg 1821, PTX.Opnd.reg 1826] } } :=
  codeSlice_at shardCode_ok (i := 457) (by kernel_rfl)

theorem code_458 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[458]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 116],
          srcs := [PTX.Opnd.reg 1821, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 458) (by kernel_rfl)

theorem code_459 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[459]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 117],
          srcs := [PTX.Opnd.reg 116, PTX.Opnd.reg 115] } } :=
  codeSlice_at shardCode_ok (i := 459) (by kernel_rfl)

theorem code_460 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[460]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1827],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 117] } } :=
  codeSlice_at shardCode_ok (i := 460) (by kernel_rfl)

theorem code_461 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[461]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1828], srcs := [PTX.Opnd.reg 1825, PTX.Opnd.reg 1827] } } :=
  codeSlice_at shardCode_ok (i := 461) (by kernel_rfl)

theorem code_462 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[462]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.min false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1088], srcs := [PTX.Opnd.reg 1818, PTX.Opnd.reg 1828] } } :=
  codeSlice_at shardCode_ok (i := 462) (by kernel_rfl)

theorem code_463 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[463]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1829], srcs := [PTX.Opnd.reg 1820, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 463) (by kernel_rfl)

theorem code_464 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[464]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1830], srcs := [PTX.Opnd.reg 1829, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 464) (by kernel_rfl)

theorem code_465 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[465]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1831], srcs := [PTX.Opnd.reg 1830, PTX.Opnd.imm 25] } } :=
  codeSlice_at shardCode_ok (i := 465) (by kernel_rfl)

theorem code_466 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[466]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1832], srcs := [PTX.Opnd.reg 1829, PTX.Opnd.reg 1831] } } :=
  codeSlice_at shardCode_ok (i := 466) (by kernel_rfl)

theorem code_467 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[467]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1833], srcs := [PTX.Opnd.reg 1832, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 467) (by kernel_rfl)

theorem code_468 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[468]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1834], srcs := [PTX.Opnd.reg 1832, PTX.Opnd.imm (-128)] } } :=
  codeSlice_at shardCode_ok (i := 468) (by kernel_rfl)

theorem code_469 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[469]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 118],
          srcs := [PTX.Opnd.reg 1829, PTX.Opnd.reg 1834] } } :=
  codeSlice_at shardCode_ok (i := 469) (by kernel_rfl)

theorem code_470 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[470]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 119],
          srcs := [PTX.Opnd.reg 1829, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 470) (by kernel_rfl)

theorem code_471 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[471]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 120],
          srcs := [PTX.Opnd.reg 119, PTX.Opnd.reg 118] } } :=
  codeSlice_at shardCode_ok (i := 471) (by kernel_rfl)

theorem code_472 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[472]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1835],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 120] } } :=
  codeSlice_at shardCode_ok (i := 472) (by kernel_rfl)

theorem code_473 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[473]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1836], srcs := [PTX.Opnd.reg 1833, PTX.Opnd.reg 1835] } } :=
  codeSlice_at shardCode_ok (i := 473) (by kernel_rfl)

theorem code_474 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[474]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.min false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1837], srcs := [PTX.Opnd.reg 1818, PTX.Opnd.reg 1836] } } :=
  codeSlice_at shardCode_ok (i := 474) (by kernel_rfl)

theorem code_475 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[475]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1089], srcs := [PTX.Opnd.reg 1837, PTX.Opnd.reg 1088] } } :=
  codeSlice_at shardCode_ok (i := 475) (by kernel_rfl)

theorem code_476 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[476]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.max false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1090], srcs := [PTX.Opnd.reg 1089, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 476) (by kernel_rfl)

theorem code_477 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[477]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 121], srcs := [PTX.Opnd.reg 1088, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 477) (by kernel_rfl)

theorem code_478 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[478]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1091], srcs := [PTX.Opnd.reg 1088, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 478) (by kernel_rfl)

theorem code_479 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[479]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1092], srcs := [PTX.Opnd.reg 1091, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 479) (by kernel_rfl)

theorem code_480 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[480]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1838],
          srcs := [PTX.Opnd.reg 1092, PTX.Opnd.imm 0, PTX.Opnd.reg 121] } } :=
  codeSlice_at shardCode_ok (i := 480) (by kernel_rfl)

theorem code_481 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[481]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1093],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 108] } } :=
  codeSlice_at shardCode_ok (i := 481) (by kernel_rfl)

theorem code_482 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[482]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 32, src := PTX.DType.int (PTX.IType.u) 16, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 1094, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1044] } } :=
  codeSlice_at shardCode_ok (i := 482) (by kernel_rfl)

theorem code_483 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[483]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1839], srcs := [PTX.Opnd.reg 1081, PTX.Opnd.reg 1082] } } :=
  codeSlice_at shardCode_ok (i := 483) (by kernel_rfl)

theorem code_484 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[484]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1095], srcs := [PTX.Opnd.reg 1839, PTX.Opnd.reg 1838] } } :=
  codeSlice_at shardCode_ok (i := 484) (by kernel_rfl)

theorem code_485 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[485]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7302], srcs := [PTX.Opnd.reg 7520, PTX.Opnd.imm 4294967295] } } :=
  codeSlice_at shardCode_ok (i := 485) (by kernel_rfl)

theorem code_486 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[486]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7172],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 486) (by kernel_rfl)

theorem code_487 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[487]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 772],
          srcs := [PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 487) (by kernel_rfl)

theorem code_488 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[488]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 4],
          srcs := [PTX.Opnd.reg 772] } } :=
  codeSlice_at shardCode_ok (i := 488) (by kernel_rfl)

theorem code_489 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[489]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1840], srcs := [PTX.Opnd.reg 7172, PTX.Opnd.imm 6] } } :=
  codeSlice_at shardCode_ok (i := 489) (by kernel_rfl)

theorem code_490 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[490]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1096], srcs := [PTX.Opnd.reg 1095, PTX.Opnd.reg 1840] } } :=
  codeSlice_at shardCode_ok (i := 490) (by kernel_rfl)

theorem code_491 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[491]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 64, src := PTX.DType.int (PTX.IType.u) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 7528, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1096] } } :=
  codeSlice_at shardCode_ok (i := 491) (by kernel_rfl)

theorem code_492 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[492]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7529], srcs := [PTX.Opnd.reg 7302, PTX.Opnd.reg 7528] } } :=
  codeSlice_at shardCode_ok (i := 492) (by kernel_rfl)

theorem code_493 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[493]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [none, some 1841], srcs := [PTX.Opnd.reg 7529] } } :=
  codeSlice_at shardCode_ok (i := 493) (by kernel_rfl)

theorem code_494 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[494]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1842], srcs := [PTX.Opnd.reg 1096, PTX.Opnd.reg 1841] } } :=
  codeSlice_at shardCode_ok (i := 494) (by kernel_rfl)

theorem code_495 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[495]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1843], srcs := [PTX.Opnd.reg 1842, PTX.Opnd.reg 1093] } } :=
  codeSlice_at shardCode_ok (i := 495) (by kernel_rfl)

theorem code_496 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[496]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1844], srcs := [PTX.Opnd.reg 1843, PTX.Opnd.reg 1841] } } :=
  codeSlice_at shardCode_ok (i := 496) (by kernel_rfl)

theorem code_497 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[497]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1097], srcs := [PTX.Opnd.reg 1844, PTX.Opnd.reg 1094] } } :=
  codeSlice_at shardCode_ok (i := 497) (by kernel_rfl)

theorem code_498 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[498]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ge) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 122],
          srcs := [PTX.Opnd.reg 1096, PTX.Opnd.reg 1086] } } :=
  codeSlice_at shardCode_ok (i := 498) (by kernel_rfl)

theorem code_499 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[499]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7173],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 499) (by kernel_rfl)

theorem code_500 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[500]? = some
    { guard := some (122, false), op := PTX.Op.bra 504 false } :=
  codeSlice_at shardCode_ok (i := 500) (by kernel_rfl)

theorem code_501 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[501]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 7530], srcs := [PTX.Opnd.reg 1097, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 501) (by kernel_rfl)

theorem code_502 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[502]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7531], srcs := [PTX.Opnd.reg 7299, PTX.Opnd.reg 7530] } } :=
  codeSlice_at shardCode_ok (i := 502) (by kernel_rfl)

theorem code_503 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[503]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7531 64, off := 0 }, dsts := [some 7173], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 503) (by kernel_rfl)

theorem code_504 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[504]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 7532], srcs := [PTX.Opnd.reg 7172, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 504) (by kernel_rfl)

theorem code_505 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[505]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7533], srcs := [PTX.Opnd.reg 7295, PTX.Opnd.reg 7532] } } :=
  codeSlice_at shardCode_ok (i := 505) (by kernel_rfl)

theorem code_506 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[506]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7533 64, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 7173], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 506) (by kernel_rfl)

theorem code_507 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[507]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7534], srcs := [PTX.Opnd.reg 7294, PTX.Opnd.reg 7532] } } :=
  codeSlice_at shardCode_ok (i := 507) (by kernel_rfl)

theorem code_508 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[508]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 32, src := PTX.DType.int (PTX.IType.u) 64, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 1845, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 7296] } } :=
  codeSlice_at shardCode_ok (i := 508) (by kernel_rfl)

theorem code_509 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[509]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1846], srcs := [PTX.Opnd.reg 1097, PTX.Opnd.reg 1845] } } :=
  codeSlice_at shardCode_ok (i := 509) (by kernel_rfl)

theorem code_510 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[510]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1847], srcs := [PTX.Opnd.reg 1096, PTX.Opnd.reg 1846] } } :=
  codeSlice_at shardCode_ok (i := 510) (by kernel_rfl)

theorem code_511 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[511]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7534 64, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 1847], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 511) (by kernel_rfl)

end PTX.Kernels.TmlFa4Fwd.Flow

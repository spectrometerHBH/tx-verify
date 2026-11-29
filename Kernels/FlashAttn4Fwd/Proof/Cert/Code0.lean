-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Cert.Shard0

@[expose] public section

set_option linter.style.longLine false

namespace PTX.Kernels.FlashAttn4Fwd.Flow
open PTX PTX.V5.Cert PTX.Kernels.FlashAttn4Fwd.Proof.Shard0

theorem code_0 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[0]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor0000o11101213_tensor0000o11101213_tensor0000o10111213_tensor0000o11101\
                213_None_None_None_Non_0_param_1" true, off := 0 }, dsts := [some 665], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 0) rfl

theorem code_1 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[1]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 3944],
          srcs := [PTX.Opnd.paramSym
              "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_object\
              _at__tensor0000o11101213_tensor0000o11101213_tensor0000o10111213_tensor0000o11101213_\
              None_None_None_Non_0_param_4"] } }) :=
  codeSlice_at shardCode_ok (i := 1) rfl

theorem code_2 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[2]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 3943],
          srcs := [PTX.Opnd.paramSym
              "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_object\
              _at__tensor0000o11101213_tensor0000o11101213_tensor0000o10111213_tensor0000o11101213_\
              None_None_None_Non_0_param_5"] } }) :=
  codeSlice_at shardCode_ok (i := 2) rfl

theorem code_3 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 3942],
          srcs := [PTX.Opnd.paramSym
              "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_object\
              _at__tensor0000o11101213_tensor0000o11101213_tensor0000o10111213_tensor0000o11101213_\
              None_None_None_Non_0_param_6"] } }) :=
  codeSlice_at shardCode_ok (i := 3) rfl

theorem code_4 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 3941],
          srcs := [PTX.Opnd.paramSym
              "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_object\
              _at__tensor0000o11101213_tensor0000o11101213_tensor0000o10111213_tensor0000o11101213_\
              None_None_None_Non_0_param_7"] } }) :=
  codeSlice_at shardCode_ok (i := 4) rfl

theorem code_5 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[5]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 8, vec := 2, ext := PTX.MemExt.zero 16,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor0000o11101213_tensor0000o11101213_tensor0000o10111213_tensor0000o11101\
                213_None_None_None_Non_0_param_11" true, off := 8 }, dsts := [some 309, some 310],
          srcs := [], mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 5) rfl

theorem code_6 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[6]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor0000o11101213_tensor0000o11101213_tensor0000o10111213_tensor0000o11101\
                213_None_None_None_Non_0_param_11" true, off := 4 }, dsts := [some 667], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 6) rfl

theorem code_7 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[7]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor0000o11101213_tensor0000o11101213_tensor0000o10111213_tensor0000o11101\
                213_None_None_None_Non_0_param_11" true, off := 0 }, dsts := [some 666], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 7) rfl

theorem code_8 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[8]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 8, vec := 2, ext := PTX.MemExt.zero 16,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor0000o11101213_tensor0000o11101213_tensor0000o10111213_tensor0000o11101\
                213_None_None_None_Non_0_param_12" true, off := 8 }, dsts := [some 311, some 312],
          srcs := [], mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 8) rfl

theorem code_9 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[9]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor0000o11101213_tensor0000o11101213_tensor0000o10111213_tensor0000o11101\
                213_None_None_None_Non_0_param_12" true, off := 4 }, dsts := [some 669], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 9) rfl

theorem code_10 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[10]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor0000o11101213_tensor0000o11101213_tensor0000o10111213_tensor0000o11101\
                213_None_None_None_Non_0_param_12" true, off := 0 }, dsts := [some 668], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 10) rfl

theorem code_11 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[11]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 670],
          srcs := [PTX.Opnd.sharedSym 0] } }) :=
  codeSlice_at shardCode_ok (i := 11) rfl

theorem code_12 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[12]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 337], srcs := [PTX.Opnd.reg 670, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 0) rfl

theorem code_13 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[13]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 671],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.tid, dim := some (PTX.Dim.x) }] } }) :=
  codeSlice_at shardCode_ok (i := 13) rfl

theorem code_14 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[14]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 672],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.tid, dim := some (PTX.Dim.y) }] } }) :=
  codeSlice_at shardCode_ok (i := 14) rfl

theorem code_15 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[15]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 673],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.tid, dim := some (PTX.Dim.z) }] } }) :=
  codeSlice_at shardCode_ok (i := 15) rfl

theorem code_16 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[16]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 674],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.ntid, dim := some (PTX.Dim.x) }] } }) :=
  codeSlice_at shardCode_ok (i := 16) rfl

theorem code_17 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[17]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 675],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.ntid, dim := some (PTX.Dim.y) }] } }) :=
  codeSlice_at shardCode_ok (i := 17) rfl

theorem code_18 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[18]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 676],
          srcs := [PTX.Opnd.reg 675, PTX.Opnd.reg 673, PTX.Opnd.reg 672] } }) :=
  codeSlice_at shardCode_ok (i := 18) rfl

theorem code_19 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[19]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 677],
          srcs := [PTX.Opnd.reg 676, PTX.Opnd.reg 674, PTX.Opnd.reg 671] } }) :=
  codeSlice_at shardCode_ok (i := 19) rfl

theorem code_20 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[20]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 678], srcs := [PTX.Opnd.reg 677, PTX.Opnd.imm 5] } }) :=
  codeSlice_at shardCode_ok (i := 20) rfl

theorem code_21 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[21]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 679], srcs := [PTX.Opnd.reg 678, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 1) rfl

theorem code_22 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[22]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 336], srcs := [PTX.Opnd.reg 679, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 2) rfl

theorem code_23 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[23]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1], srcs := [PTX.Opnd.reg 336, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 23) rfl

theorem code_24 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[24]? = some (
    { guard := some (1, false), op := PTX.Op.bra 33 false }) :=
  codeSlice_at shardCode_ok (i := 24) rfl

theorem code_25 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[25]? = some (
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 4065 (PTX.Opnd.reg 3944)) }) :=
  codeSlice_at shardCode_ok (i := 25) rfl

theorem code_26 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[26]? = some (
    { guard := none, op := PTX.Op.prefetchTensorMap true 64 (PTX.Opnd.reg 4065) }) :=
  codeSlice_at shardCode_ok (i := 26) rfl

theorem code_27 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[27]? = some (
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 4066 (PTX.Opnd.reg 3943)) }) :=
  codeSlice_at shardCode_ok (i := 27) rfl

theorem code_28 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[28]? = some (
    { guard := none, op := PTX.Op.prefetchTensorMap true 64 (PTX.Opnd.reg 4066) }) :=
  codeSlice_at shardCode_ok (i := 28) rfl

theorem code_29 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[29]? = some (
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 4067 (PTX.Opnd.reg 3942)) }) :=
  codeSlice_at shardCode_ok (i := 29) rfl

theorem code_30 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[30]? = some (
    { guard := none, op := PTX.Op.prefetchTensorMap true 64 (PTX.Opnd.reg 4067) }) :=
  codeSlice_at shardCode_ok (i := 30) rfl

theorem code_31 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[31]? = some (
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 4068 (PTX.Opnd.reg 3941)) }) :=
  codeSlice_at shardCode_ok (i := 31) rfl

theorem code_32 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[32]? = some (
    { guard := none, op := PTX.Op.prefetchTensorMap true 64 (PTX.Opnd.reg 4068) }) :=
  codeSlice_at shardCode_ok (i := 32) rfl

theorem code_33 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[33]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 680],
          srcs :=
            [PTX.Opnd.sreg { name := PTX.SRegName.ctaid, dim := some (PTX.Dim.x) }] } }) :=
  codeSlice_at shardCode_ok (i := 33) rfl

theorem code_34 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[34]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 338], srcs := [PTX.Opnd.reg 680, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 34) rfl

theorem code_35 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[35]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 956], srcs := [PTX.Opnd.reg 337, PTX.Opnd.imm 320] } }) :=
  codeSlice_at shardCode_ok (i := 35) rfl

theorem code_36 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[36]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 2], srcs := [PTX.Opnd.reg 336, PTX.Opnd.imm 12] } }) :=
  codeSlice_at shardCode_ok (i := 36) rfl

theorem code_37 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[37]? = some (
    { guard := some (2, false), op := PTX.Op.bra 43 false }) :=
  codeSlice_at shardCode_ok (i := 37) rfl

theorem code_38 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[38]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 681, some 3], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 3) rfl

theorem code_39 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[39]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 4],
          srcs := [PTX.Opnd.reg 3] } }) :=
  codeSlice_at shardCode_ok (i := 39) rfl

theorem code_40 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[40]? = some (
    { guard := some (4, false), op := PTX.Op.bra 43 false }) :=
  codeSlice_at shardCode_ok (i := 40) rfl

theorem code_41 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[41]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 682],
          srcs := [PTX.Opnd.imm 32] } }) :=
  codeSlice_at shardCode_ok (i := 41) rfl

theorem code_42 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[42]? = some (
    { guard := none, op := PTX.Op.mbarInit 956 0 (PTX.Opnd.reg 682) }) :=
  codeTable_at siteTable_ok (i := 4) rfl

theorem code_43 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[43]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 5], srcs := [PTX.Opnd.reg 336, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 43) rfl

theorem code_44 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[44]? = some (
    { guard := none, op := PTX.Op.fenceMbarInit }) :=
  codeTable_at siteTable_ok (i := 5) rfl

theorem code_45 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[45]? = some (
    { guard := some (5, false), op := PTX.Op.bra 52 false }) :=
  codeSlice_at shardCode_ok (i := 45) rfl

theorem code_46 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[46]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 683, some 6], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 6) rfl

theorem code_47 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[47]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 7],
          srcs := [PTX.Opnd.reg 6] } }) :=
  codeSlice_at shardCode_ok (i := 47) rfl

theorem code_48 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[48]? = some (
    { guard := some (7, false), op := PTX.Op.bra 52 false }) :=
  codeSlice_at shardCode_ok (i := 48) rfl

theorem code_49 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[49]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 684],
          srcs := [PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 49) rfl

theorem code_50 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[50]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 0 (PTX.Opnd.reg 684) }) :=
  codeTable_at siteTable_ok (i := 7) rfl

theorem code_51 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[51]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 8 (PTX.Opnd.reg 684) }) :=
  codeTable_at siteTable_ok (i := 8) rfl

theorem code_52 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[52]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 8], srcs := [PTX.Opnd.reg 336, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 52) rfl

theorem code_53 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[53]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 756], srcs := [PTX.Opnd.reg 337, PTX.Opnd.imm 16] } }) :=
  codeSlice_at shardCode_ok (i := 53) rfl

theorem code_54 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[54]? = some (
    { guard := some (8, false), op := PTX.Op.bra 61 false }) :=
  codeSlice_at shardCode_ok (i := 54) rfl

theorem code_55 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[55]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 685, some 9], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 9) rfl

theorem code_56 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[56]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 10],
          srcs := [PTX.Opnd.reg 9] } }) :=
  codeSlice_at shardCode_ok (i := 56) rfl

theorem code_57 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[57]? = some (
    { guard := some (10, false), op := PTX.Op.bra 61 false }) :=
  codeSlice_at shardCode_ok (i := 57) rfl

theorem code_58 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[58]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 686],
          srcs := [PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 58) rfl

theorem code_59 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[59]? = some (
    { guard := none, op := PTX.Op.mbarInit 756 0 (PTX.Opnd.reg 686) }) :=
  codeTable_at siteTable_ok (i := 10) rfl

theorem code_60 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[60]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 24 (PTX.Opnd.reg 686) }) :=
  codeTable_at siteTable_ok (i := 11) rfl

theorem code_61 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[61]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 11], srcs := [PTX.Opnd.reg 336, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 61) rfl

theorem code_62 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[62]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 687],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.clusterCtarank, dim := none }] } }) :=
  codeSlice_at shardCode_ok (i := 62) rfl

theorem code_63 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[63]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 339], srcs := [PTX.Opnd.reg 687, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 12) rfl

theorem code_64 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[64]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 688], srcs := [PTX.Opnd.reg 339, PTX.Opnd.imm 31] } }) :=
  codeSlice_at shardCode_ok (i := 64) rfl

theorem code_65 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[65]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 689], srcs := [PTX.Opnd.reg 339, PTX.Opnd.reg 688] } }) :=
  codeSlice_at shardCode_ok (i := 65) rfl

theorem code_66 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[66]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 690], srcs := [PTX.Opnd.reg 689, PTX.Opnd.imm (-2)] } }) :=
  codeSlice_at shardCode_ok (i := 66) rfl

theorem code_67 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[67]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 691], srcs := [PTX.Opnd.reg 339, PTX.Opnd.reg 690] } }) :=
  codeSlice_at shardCode_ok (i := 67) rfl

theorem code_68 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[68]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 692],
          srcs := [PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 68) rfl

theorem code_69 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[69]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 693], srcs := [PTX.Opnd.reg 692, PTX.Opnd.reg 691] } }) :=
  codeSlice_at shardCode_ok (i := 69) rfl

theorem code_70 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[70]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 694], srcs := [PTX.Opnd.reg 691, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 70) rfl

theorem code_71 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[71]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 695], srcs := [PTX.Opnd.reg 692, PTX.Opnd.reg 694] } }) :=
  codeSlice_at shardCode_ok (i := 71) rfl

theorem code_72 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[72]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 696], srcs := [PTX.Opnd.reg 695, PTX.Opnd.reg 693] } }) :=
  codeSlice_at shardCode_ok (i := 72) rfl

theorem code_73 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[73]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 16, src := PTX.DType.int (PTX.IType.u) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 308, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 696] } }) :=
  codeSlice_at shardCode_ok (i := 73) rfl

theorem code_74 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[74]? = some (
    { guard := some (11, false), op := PTX.Op.bra 85 false }) :=
  codeSlice_at shardCode_ok (i := 74) rfl

theorem code_75 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[75]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 697, some 12], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 13) rfl

theorem code_76 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[76]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 13],
          srcs := [PTX.Opnd.reg 12] } }) :=
  codeSlice_at shardCode_ok (i := 76) rfl

theorem code_77 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[77]? = some (
    { guard := some (13, false), op := PTX.Op.bra 85 false }) :=
  codeSlice_at shardCode_ok (i := 77) rfl

theorem code_78 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[78]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 698],
          srcs := [PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 78) rfl

theorem code_79 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[79]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 32 (PTX.Opnd.reg 698) }) :=
  codeTable_at siteTable_ok (i := 14) rfl

theorem code_80 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[80]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 40 (PTX.Opnd.reg 698) }) :=
  codeTable_at siteTable_ok (i := 15) rfl

theorem code_81 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[81]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 48 (PTX.Opnd.reg 698) }) :=
  codeTable_at siteTable_ok (i := 16) rfl

theorem code_82 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[82]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 56 (PTX.Opnd.reg 698) }) :=
  codeTable_at siteTable_ok (i := 17) rfl

theorem code_83 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[83]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 64 (PTX.Opnd.reg 698) }) :=
  codeTable_at siteTable_ok (i := 18) rfl

theorem code_84 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[84]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 72 (PTX.Opnd.reg 698) }) :=
  codeTable_at siteTable_ok (i := 19) rfl

theorem code_85 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[85]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 340], srcs := [PTX.Opnd.reg 337, PTX.Opnd.imm 128] } }) :=
  codeSlice_at shardCode_ok (i := 85) rfl

theorem code_86 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[86]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 14], srcs := [PTX.Opnd.reg 336, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 86) rfl

theorem code_87 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[87]? = some (
    { guard := some (14, false), op := PTX.Op.bra 104 false }) :=
  codeSlice_at shardCode_ok (i := 87) rfl

theorem code_88 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[88]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 699, some 15], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 20) rfl

theorem code_89 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[89]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 16],
          srcs := [PTX.Opnd.reg 15] } }) :=
  codeSlice_at shardCode_ok (i := 89) rfl

theorem code_90 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[90]? = some (
    { guard := some (16, false), op := PTX.Op.bra 98 false }) :=
  codeSlice_at shardCode_ok (i := 90) rfl

theorem code_91 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[91]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 700],
          srcs := [PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 91) rfl

theorem code_92 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[92]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 80 (PTX.Opnd.reg 700) }) :=
  codeTable_at siteTable_ok (i := 21) rfl

theorem code_93 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[93]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 88 (PTX.Opnd.reg 700) }) :=
  codeTable_at siteTable_ok (i := 22) rfl

theorem code_94 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[94]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 96 (PTX.Opnd.reg 700) }) :=
  codeTable_at siteTable_ok (i := 23) rfl

theorem code_95 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[95]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 104 (PTX.Opnd.reg 700) }) :=
  codeTable_at siteTable_ok (i := 24) rfl

theorem code_96 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[96]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 112 (PTX.Opnd.reg 700) }) :=
  codeTable_at siteTable_ok (i := 25) rfl

theorem code_97 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[97]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 120 (PTX.Opnd.reg 700) }) :=
  codeTable_at siteTable_ok (i := 26) rfl

theorem code_98 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[98]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 701, some 17], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 27) rfl

theorem code_99 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[99]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 18],
          srcs := [PTX.Opnd.reg 17] } }) :=
  codeSlice_at shardCode_ok (i := 99) rfl

theorem code_100 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[100]? = some (
    { guard := some (18, false), op := PTX.Op.bra 104 false }) :=
  codeSlice_at shardCode_ok (i := 100) rfl

theorem code_101 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[101]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 702],
          srcs := [PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 101) rfl

theorem code_102 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[102]? = some (
    { guard := none, op := PTX.Op.mbarInit 340 0 (PTX.Opnd.reg 702) }) :=
  codeTable_at siteTable_ok (i := 28) rfl

theorem code_103 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[103]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 136 (PTX.Opnd.reg 702) }) :=
  codeTable_at siteTable_ok (i := 29) rfl

theorem code_104 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[104]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 19], srcs := [PTX.Opnd.reg 336, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 104) rfl

theorem code_105 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[105]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 341], srcs := [PTX.Opnd.reg 337, PTX.Opnd.imm 144] } }) :=
  codeSlice_at shardCode_ok (i := 105) rfl

theorem code_106 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[106]? = some (
    { guard := some (19, false), op := PTX.Op.bra 113 false }) :=
  codeSlice_at shardCode_ok (i := 106) rfl

theorem code_107 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[107]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 703, some 20], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 30) rfl

theorem code_108 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[108]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 21],
          srcs := [PTX.Opnd.reg 20] } }) :=
  codeSlice_at shardCode_ok (i := 108) rfl

theorem code_109 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[109]? = some (
    { guard := some (21, false), op := PTX.Op.bra 113 false }) :=
  codeSlice_at shardCode_ok (i := 109) rfl

theorem code_110 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[110]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 704],
          srcs := [PTX.Opnd.imm 512] } }) :=
  codeSlice_at shardCode_ok (i := 110) rfl

theorem code_111 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[111]? = some (
    { guard := none, op := PTX.Op.mbarInit 341 0 (PTX.Opnd.reg 704) }) :=
  codeTable_at siteTable_ok (i := 31) rfl

theorem code_112 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[112]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 152 (PTX.Opnd.reg 704) }) :=
  codeTable_at siteTable_ok (i := 32) rfl

theorem code_113 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[113]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 935], srcs := [PTX.Opnd.reg 337, PTX.Opnd.imm 160] } }) :=
  codeSlice_at shardCode_ok (i := 113) rfl

theorem code_114 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[114]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 22], srcs := [PTX.Opnd.reg 336, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 114) rfl

theorem code_115 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[115]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 705], srcs := [PTX.Opnd.reg 689, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 115) rfl

theorem code_116 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[116]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 23], srcs := [PTX.Opnd.reg 339, PTX.Opnd.reg 690] } }) :=
  codeSlice_at shardCode_ok (i := 116) rfl

theorem code_117 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[117]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 24], srcs := [PTX.Opnd.reg 339, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 117) rfl

theorem code_118 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[118]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 25],
          srcs := [PTX.Opnd.reg 24, PTX.Opnd.reg 23] } }) :=
  codeSlice_at shardCode_ok (i := 118) rfl

theorem code_119 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[119]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 706],
          srcs := [PTX.Opnd.imm (-1), PTX.Opnd.imm 0, PTX.Opnd.reg 25] } }) :=
  codeSlice_at shardCode_ok (i := 119) rfl

theorem code_120 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[120]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 707], srcs := [PTX.Opnd.reg 705, PTX.Opnd.reg 706] } }) :=
  codeSlice_at shardCode_ok (i := 120) rfl

theorem code_121 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[121]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 342], srcs := [PTX.Opnd.reg 707, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 121) rfl

theorem code_122 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[122]? = some (
    { guard := some (22, false), op := PTX.Op.bra 129 false }) :=
  codeSlice_at shardCode_ok (i := 122) rfl

theorem code_123 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[123]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 708, some 26], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 33) rfl

theorem code_124 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[124]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 27],
          srcs := [PTX.Opnd.reg 26] } }) :=
  codeSlice_at shardCode_ok (i := 124) rfl

theorem code_125 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[125]? = some (
    { guard := some (27, false), op := PTX.Op.bra 129 false }) :=
  codeSlice_at shardCode_ok (i := 125) rfl

theorem code_126 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[126]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 709],
          srcs := [PTX.Opnd.imm 8] } }) :=
  codeSlice_at shardCode_ok (i := 126) rfl

theorem code_127 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[127]? = some (
    { guard := none, op := PTX.Op.mbarInit 935 0 (PTX.Opnd.reg 709) }) :=
  codeTable_at siteTable_ok (i := 34) rfl

theorem code_128 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[128]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 168 (PTX.Opnd.reg 709) }) :=
  codeTable_at siteTable_ok (i := 35) rfl

theorem code_129 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[129]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3250], srcs := [PTX.Opnd.reg 337, PTX.Opnd.imm 192] } }) :=
  codeSlice_at shardCode_ok (i := 129) rfl

theorem code_130 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[130]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 28], srcs := [PTX.Opnd.reg 336, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 130) rfl

theorem code_131 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[131]? = some (
    { guard := some (28, false), op := PTX.Op.bra 144 false }) :=
  codeSlice_at shardCode_ok (i := 131) rfl

theorem code_132 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[132]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 710, some 29], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 36) rfl

theorem code_133 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[133]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 30],
          srcs := [PTX.Opnd.reg 29] } }) :=
  codeSlice_at shardCode_ok (i := 133) rfl

theorem code_134 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[134]? = some (
    { guard := some (30, false), op := PTX.Op.bra 138 false }) :=
  codeSlice_at shardCode_ok (i := 134) rfl

theorem code_135 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[135]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 711],
          srcs := [PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 135) rfl

theorem code_136 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[136]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 176 (PTX.Opnd.reg 711) }) :=
  codeTable_at siteTable_ok (i := 37) rfl

theorem code_137 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[137]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 184 (PTX.Opnd.reg 711) }) :=
  codeTable_at siteTable_ok (i := 38) rfl

theorem code_138 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[138]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 712, some 31], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 39) rfl

theorem code_139 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[139]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 32],
          srcs := [PTX.Opnd.reg 31] } }) :=
  codeSlice_at shardCode_ok (i := 139) rfl

theorem code_140 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[140]? = some (
    { guard := some (32, false), op := PTX.Op.bra 144 false }) :=
  codeSlice_at shardCode_ok (i := 140) rfl

theorem code_141 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[141]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 713],
          srcs := [PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 141) rfl

theorem code_142 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[142]? = some (
    { guard := none, op := PTX.Op.mbarInit 3250 0 (PTX.Opnd.reg 713) }) :=
  codeTable_at siteTable_ok (i := 40) rfl

theorem code_143 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[143]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 200 (PTX.Opnd.reg 713) }) :=
  codeTable_at siteTable_ok (i := 41) rfl

theorem code_144 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[144]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 33], srcs := [PTX.Opnd.reg 336, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 144) rfl

theorem code_145 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[145]? = some (
    { guard := some (33, false), op := PTX.Op.bra 158 false }) :=
  codeSlice_at shardCode_ok (i := 145) rfl

theorem code_146 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[146]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 714, some 34], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 42) rfl

theorem code_147 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[147]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 35],
          srcs := [PTX.Opnd.reg 34] } }) :=
  codeSlice_at shardCode_ok (i := 147) rfl

theorem code_148 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[148]? = some (
    { guard := some (35, false), op := PTX.Op.bra 152 false }) :=
  codeSlice_at shardCode_ok (i := 148) rfl

theorem code_149 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[149]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 715],
          srcs := [PTX.Opnd.imm 256] } }) :=
  codeSlice_at shardCode_ok (i := 149) rfl

theorem code_150 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[150]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 208 (PTX.Opnd.reg 715) }) :=
  codeTable_at siteTable_ok (i := 43) rfl

theorem code_151 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[151]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 216 (PTX.Opnd.reg 715) }) :=
  codeTable_at siteTable_ok (i := 44) rfl

theorem code_152 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[152]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 716, some 36], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 45) rfl

theorem code_153 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[153]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 37],
          srcs := [PTX.Opnd.reg 36] } }) :=
  codeSlice_at shardCode_ok (i := 153) rfl

theorem code_154 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[154]? = some (
    { guard := some (37, false), op := PTX.Op.bra 158 false }) :=
  codeSlice_at shardCode_ok (i := 154) rfl

theorem code_155 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[155]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 717],
          srcs := [PTX.Opnd.imm 128] } }) :=
  codeSlice_at shardCode_ok (i := 155) rfl

theorem code_156 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[156]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 224 (PTX.Opnd.reg 717) }) :=
  codeTable_at siteTable_ok (i := 46) rfl

theorem code_157 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[157]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 232 (PTX.Opnd.reg 717) }) :=
  codeTable_at siteTable_ok (i := 47) rfl

theorem code_158 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[158]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 970], srcs := [PTX.Opnd.reg 337, PTX.Opnd.imm 256] } }) :=
  codeSlice_at shardCode_ok (i := 158) rfl

theorem code_159 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[159]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 38], srcs := [PTX.Opnd.reg 336, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 159) rfl

theorem code_160 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[160]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 343], srcs := [PTX.Opnd.reg 337, PTX.Opnd.imm 240] } }) :=
  codeSlice_at shardCode_ok (i := 160) rfl

theorem code_161 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[161]? = some (
    { guard := some (38, false), op := PTX.Op.bra 174 false }) :=
  codeSlice_at shardCode_ok (i := 161) rfl

theorem code_162 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[162]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 718, some 39], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 48) rfl

theorem code_163 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[163]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 40],
          srcs := [PTX.Opnd.reg 39] } }) :=
  codeSlice_at shardCode_ok (i := 163) rfl

theorem code_164 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[164]? = some (
    { guard := some (40, false), op := PTX.Op.bra 168 false }) :=
  codeSlice_at shardCode_ok (i := 164) rfl

theorem code_165 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[165]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 719],
          srcs := [PTX.Opnd.imm 128] } }) :=
  codeSlice_at shardCode_ok (i := 165) rfl

theorem code_166 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[166]? = some (
    { guard := none, op := PTX.Op.mbarInit 343 0 (PTX.Opnd.reg 719) }) :=
  codeTable_at siteTable_ok (i := 49) rfl

theorem code_167 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[167]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 248 (PTX.Opnd.reg 719) }) :=
  codeTable_at siteTable_ok (i := 50) rfl

theorem code_168 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[168]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 720, some 41], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 51) rfl

theorem code_169 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[169]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 42],
          srcs := [PTX.Opnd.reg 41] } }) :=
  codeSlice_at shardCode_ok (i := 169) rfl

theorem code_170 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[170]? = some (
    { guard := some (42, false), op := PTX.Op.bra 174 false }) :=
  codeSlice_at shardCode_ok (i := 170) rfl

theorem code_171 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[171]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 721],
          srcs := [PTX.Opnd.imm 128] } }) :=
  codeSlice_at shardCode_ok (i := 171) rfl

theorem code_172 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[172]? = some (
    { guard := none, op := PTX.Op.mbarInit 970 0 (PTX.Opnd.reg 721) }) :=
  codeTable_at siteTable_ok (i := 52) rfl

theorem code_173 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[173]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 264 (PTX.Opnd.reg 721) }) :=
  codeTable_at siteTable_ok (i := 53) rfl

theorem code_174 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[174]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 43], srcs := [PTX.Opnd.reg 336, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 174) rfl

theorem code_175 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[175]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3251], srcs := [PTX.Opnd.reg 337, PTX.Opnd.imm 272] } }) :=
  codeSlice_at shardCode_ok (i := 175) rfl

theorem code_176 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[176]? = some (
    { guard := some (43, false), op := PTX.Op.bra 183 false }) :=
  codeSlice_at shardCode_ok (i := 176) rfl

theorem code_177 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[177]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 722, some 44], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 54) rfl

theorem code_178 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[178]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 45],
          srcs := [PTX.Opnd.reg 44] } }) :=
  codeSlice_at shardCode_ok (i := 178) rfl

theorem code_179 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[179]? = some (
    { guard := some (45, false), op := PTX.Op.bra 183 false }) :=
  codeSlice_at shardCode_ok (i := 179) rfl

theorem code_180 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[180]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 723],
          srcs := [PTX.Opnd.imm 32] } }) :=
  codeSlice_at shardCode_ok (i := 180) rfl

theorem code_181 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[181]? = some (
    { guard := none, op := PTX.Op.mbarInit 3251 0 (PTX.Opnd.reg 723) }) :=
  codeTable_at siteTable_ok (i := 55) rfl

theorem code_182 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[182]? = some (
    { guard := none, op := PTX.Op.mbarInit 337 280 (PTX.Opnd.reg 723) }) :=
  codeTable_at siteTable_ok (i := 56) rfl

theorem code_183 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[183]? = some (
    { guard := none, op := PTX.Op.fenceMbarInit }) :=
  codeTable_at siteTable_ok (i := 57) rfl

theorem code_184 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[184]? = some (
    { guard := none, op := PTX.Op.cluster (PTX.ClusterOp.arrive false false) }) :=
  codeTable_at siteTable_ok (i := 58) rfl

theorem code_185 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[185]? = some (
    { guard := none, op := PTX.Op.cluster (PTX.ClusterOp.wait false) }) :=
  codeTable_at siteTable_ok (i := 59) rfl

theorem code_186 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[186]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 3936],
          srcs :=
            [PTX.Opnd.sreg { name := PTX.SRegName.clusterid, dim := some (PTX.Dim.x) }] } }) :=
  codeSlice_at shardCode_ok (i := 186) rfl

theorem code_187 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[187]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 46], srcs := [PTX.Opnd.reg 336, PTX.Opnd.imm 14] } }) :=
  codeSlice_at shardCode_ok (i := 187) rfl

theorem code_188 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[188]? = some (
    { guard := some (46, false), op := PTX.Op.bra 193 false }) :=
  codeSlice_at shardCode_ok (i := 188) rfl

theorem code_189 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[189]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 47], srcs := [PTX.Opnd.reg 336, PTX.Opnd.imm 15] } }) :=
  codeSlice_at shardCode_ok (i := 189) rfl

theorem code_190 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[190]? = some (
    { guard := some (47, false), op := PTX.Op.bra 538 false }) :=
  codeSlice_at shardCode_ok (i := 190) rfl

theorem code_191 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[191]? = some (
    { guard := none, op := PTX.Op.setMaxReg false 72 }) :=
  codeTable_at siteTable_ok (i := 60) rfl

theorem code_192 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[192]? = some (
    { guard := none, op := PTX.Op.bra 538 true }) :=
  codeSlice_at shardCode_ok (i := 192) rfl

theorem code_193 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[193]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr :=
            { base := PTX.AddrBase.param
                "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_obje\
                ct_at__tensor0000o11101213_tensor0000o11101213_tensor0000o10111213_tensor0000o11101\
                213_None_None_None_Non_0_param_13" false, off := 0 }, dsts := [some 3903],
          srcs := [], mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 193) rfl

theorem code_194 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[194]? = some (
    { guard := none, op := PTX.Op.setMaxReg false 72 }) :=
  codeTable_at siteTable_ok (i := 61) rfl

theorem code_195 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[195]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 32, src := PTX.DType.int (PTX.IType.u) 16, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 344, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 309] } }) :=
  codeSlice_at shardCode_ok (i := 195) rfl

theorem code_196 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[196]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 32, src := PTX.DType.int (PTX.IType.u) 16, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 345, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 310] } }) :=
  codeSlice_at shardCode_ok (i := 196) rfl

theorem code_197 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[197]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.hi), ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 724], srcs := [PTX.Opnd.reg 667, PTX.Opnd.reg 3936] } }) :=
  codeSlice_at shardCode_ok (i := 197) rfl

theorem code_198 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[198]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 725], srcs := [PTX.Opnd.reg 3936, PTX.Opnd.reg 724] } }) :=
  codeSlice_at shardCode_ok (i := 198) rfl

theorem code_199 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[199]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 726], srcs := [PTX.Opnd.reg 725, PTX.Opnd.reg 344] } }) :=
  codeSlice_at shardCode_ok (i := 199) rfl

theorem code_200 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[200]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 727], srcs := [PTX.Opnd.reg 726, PTX.Opnd.reg 724] } }) :=
  codeSlice_at shardCode_ok (i := 200) rfl

theorem code_201 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[201]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 346], srcs := [PTX.Opnd.reg 727, PTX.Opnd.reg 345] } }) :=
  codeSlice_at shardCode_ok (i := 201) rfl

theorem code_202 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[202]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 347], srcs := [PTX.Opnd.reg 346, PTX.Opnd.reg 666] } }) :=
  codeSlice_at shardCode_ok (i := 202) rfl

theorem code_203 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[203]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 32, src := PTX.DType.int (PTX.IType.u) 16, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 348, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 311] } }) :=
  codeSlice_at shardCode_ok (i := 203) rfl

theorem code_204 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[204]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 32, src := PTX.DType.int (PTX.IType.u) 16, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 349, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 312] } }) :=
  codeSlice_at shardCode_ok (i := 204) rfl

theorem code_205 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[205]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.hi), ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 728], srcs := [PTX.Opnd.reg 346, PTX.Opnd.reg 669] } }) :=
  codeSlice_at shardCode_ok (i := 205) rfl

theorem code_206 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[206]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 729], srcs := [PTX.Opnd.reg 346, PTX.Opnd.reg 728] } }) :=
  codeSlice_at shardCode_ok (i := 206) rfl

theorem code_207 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[207]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 730], srcs := [PTX.Opnd.reg 729, PTX.Opnd.reg 348] } }) :=
  codeSlice_at shardCode_ok (i := 207) rfl

theorem code_208 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[208]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 731], srcs := [PTX.Opnd.reg 730, PTX.Opnd.reg 728] } }) :=
  codeSlice_at shardCode_ok (i := 208) rfl

theorem code_209 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[209]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 3909], srcs := [PTX.Opnd.reg 731, PTX.Opnd.reg 349] } }) :=
  codeSlice_at shardCode_ok (i := 209) rfl

theorem code_210 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[210]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 732], srcs := [PTX.Opnd.reg 665, PTX.Opnd.imm 31] } }) :=
  codeSlice_at shardCode_ok (i := 210) rfl

theorem code_211 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[211]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 733], srcs := [PTX.Opnd.reg 732, PTX.Opnd.imm 25] } }) :=
  codeSlice_at shardCode_ok (i := 211) rfl

theorem code_212 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[212]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 734], srcs := [PTX.Opnd.reg 665, PTX.Opnd.reg 733] } }) :=
  codeSlice_at shardCode_ok (i := 212) rfl

theorem code_213 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[213]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 735], srcs := [PTX.Opnd.reg 734, PTX.Opnd.imm 7] } }) :=
  codeSlice_at shardCode_ok (i := 213) rfl

theorem code_214 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[214]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 736], srcs := [PTX.Opnd.reg 734, PTX.Opnd.imm (-128)] } }) :=
  codeSlice_at shardCode_ok (i := 214) rfl

theorem code_215 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[215]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 48], srcs := [PTX.Opnd.reg 665, PTX.Opnd.reg 736] } }) :=
  codeSlice_at shardCode_ok (i := 215) rfl

theorem code_216 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[216]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 49], srcs := [PTX.Opnd.reg 665, PTX.Opnd.imm (-1)] } }) :=
  codeSlice_at shardCode_ok (i := 216) rfl

theorem code_217 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[217]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 50],
          srcs := [PTX.Opnd.reg 49, PTX.Opnd.reg 48] } }) :=
  codeSlice_at shardCode_ok (i := 217) rfl

theorem code_218 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[218]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 737], srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 50] } }) :=
  codeSlice_at shardCode_ok (i := 218) rfl

theorem code_219 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[219]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 350], srcs := [PTX.Opnd.reg 735, PTX.Opnd.reg 737] } }) :=
  codeSlice_at shardCode_ok (i := 219) rfl

theorem code_220 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[220]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 351], srcs := [PTX.Opnd.reg 350, PTX.Opnd.imm (-1)] } }) :=
  codeSlice_at shardCode_ok (i := 220) rfl

theorem code_221 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[221]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 352], srcs := [PTX.Opnd.reg 351, PTX.Opnd.imm 7] } }) :=
  codeSlice_at shardCode_ok (i := 221) rfl

theorem code_222 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[222]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 353], srcs := [PTX.Opnd.reg 337, PTX.Opnd.imm (-16777217)] } }) :=
  codeSlice_at shardCode_ok (i := 222) rfl

theorem code_223 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[223]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 830], srcs := [PTX.Opnd.reg 337, PTX.Opnd.imm 24] } }) :=
  codeSlice_at shardCode_ok (i := 223) rfl

theorem code_224 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[224]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 354], srcs := [PTX.Opnd.reg 337, PTX.Opnd.imm 8] } }) :=
  codeSlice_at shardCode_ok (i := 224) rfl

theorem code_225 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[225]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 355], srcs := [PTX.Opnd.reg 354, PTX.Opnd.imm (-16777217)] } }) :=
  codeSlice_at shardCode_ok (i := 225) rfl

theorem code_226 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[226]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ge) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 51],
          srcs := [PTX.Opnd.reg 3936, PTX.Opnd.reg 3903] } }) :=
  codeSlice_at shardCode_ok (i := 226) rfl

theorem code_227 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[227]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 3913],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 227) rfl

theorem code_228 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[228]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 3915],
          srcs := [PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 228) rfl

theorem code_229 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[229]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 3914],
          srcs := [PTX.Opnd.reg 3915] } }) :=
  codeSlice_at shardCode_ok (i := 229) rfl

theorem code_230 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[230]? = some (
    { guard := some (51, false), op := PTX.Op.bra 467 false }) :=
  codeSlice_at shardCode_ok (i := 230) rfl

theorem code_231 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[231]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 64, src := PTX.DType.int (PTX.IType.u) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4069, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 337] } }) :=
  codeSlice_at shardCode_ok (i := 231) rfl

theorem code_232 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[232]? = some (
    { guard := none,
      op := PTX.Op.addr (PTX.AddrInstr.cvta false (PTX.StateSpace.shared (PTX.SharedWindow.cta)) 64
          4070 (PTX.Opnd.reg 4069)) }) :=
  codeSlice_at shardCode_ok (i := 232) rfl

theorem code_233 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[233]? = some (
    { guard := none,
      op := PTX.Op.addr (PTX.AddrInstr.cvta true (PTX.StateSpace.shared (PTX.SharedWindow.cluster))
          64 4071 (PTX.Opnd.reg 4070)) }) :=
  codeSlice_at shardCode_ok (i := 233) rfl

theorem code_234 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[234]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 32, src := PTX.DType.int (PTX.IType.u) 64, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 356, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4071] } }) :=
  codeSlice_at shardCode_ok (i := 234) rfl

theorem code_235 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[235]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 357], srcs := [PTX.Opnd.reg 356, PTX.Opnd.imm 68608] } }) :=
  codeSlice_at shardCode_ok (i := 235) rfl

theorem code_236 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[236]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 358], srcs := [PTX.Opnd.reg 356, PTX.Opnd.imm 84992] } }) :=
  codeSlice_at shardCode_ok (i := 236) rfl

theorem code_237 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[237]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 359], srcs := [PTX.Opnd.reg 356, PTX.Opnd.imm 101376] } }) :=
  codeSlice_at shardCode_ok (i := 237) rfl

theorem code_238 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[238]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 360], srcs := [PTX.Opnd.reg 356, PTX.Opnd.imm 117760] } }) :=
  codeSlice_at shardCode_ok (i := 238) rfl

theorem code_239 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[239]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 361],
          srcs :=
            [PTX.Opnd.sreg { name := PTX.SRegName.nclusterid, dim := some (PTX.Dim.x) }] } }) :=
  codeSlice_at shardCode_ok (i := 239) rfl

theorem code_240 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[240]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 362], srcs := [PTX.Opnd.reg 350, PTX.Opnd.imm (-2)] } }) :=
  codeSlice_at shardCode_ok (i := 240) rfl

theorem code_241 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[241]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 738], srcs := [PTX.Opnd.reg 3909, PTX.Opnd.reg 668] } }) :=
  codeSlice_at shardCode_ok (i := 241) rfl

theorem code_242 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[242]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3910], srcs := [PTX.Opnd.reg 346, PTX.Opnd.reg 738] } }) :=
  codeSlice_at shardCode_ok (i := 242) rfl

theorem code_243 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[243]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3911], srcs := [PTX.Opnd.reg 3936, PTX.Opnd.reg 347] } }) :=
  codeSlice_at shardCode_ok (i := 243) rfl

theorem code_244 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[244]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 3913],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 244) rfl

theorem code_245 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[245]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 3914],
          srcs := [PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 245) rfl

theorem code_246 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[246]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 3908],
          srcs := [PTX.Opnd.reg 3936] } }) :=
  codeSlice_at shardCode_ok (i := 246) rfl

theorem code_247 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[247]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 3915],
          srcs := [PTX.Opnd.reg 3914] } }) :=
  codeSlice_at shardCode_ok (i := 247) rfl

theorem code_248 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[248]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 52], srcs := [PTX.Opnd.reg 338, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 248) rfl

theorem code_249 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[249]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 740], srcs := [PTX.Opnd.reg 338, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 62) rfl

theorem code_250 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[250]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 741], srcs := [PTX.Opnd.reg 740, PTX.Opnd.imm 31] } }) :=
  codeSlice_at shardCode_ok (i := 250) rfl

theorem code_251 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[251]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 742], srcs := [PTX.Opnd.reg 740, PTX.Opnd.reg 741] } }) :=
  codeSlice_at shardCode_ok (i := 251) rfl

theorem code_252 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[252]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 743], srcs := [PTX.Opnd.reg 742, PTX.Opnd.imm (-2)] } }) :=
  codeSlice_at shardCode_ok (i := 252) rfl

theorem code_253 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[253]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 744], srcs := [PTX.Opnd.reg 740, PTX.Opnd.reg 743] } }) :=
  codeSlice_at shardCode_ok (i := 253) rfl

theorem code_254 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[254]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 363], srcs := [PTX.Opnd.reg 744, PTX.Opnd.imm 6] } }) :=
  codeSlice_at shardCode_ok (i := 254) rfl

theorem code_255 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[255]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 745], srcs := [PTX.Opnd.reg 3911, PTX.Opnd.imm 9] } }) :=
  codeSlice_at shardCode_ok (i := 255) rfl

theorem code_256 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[256]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 746], srcs := [PTX.Opnd.reg 744, PTX.Opnd.imm 7] } }) :=
  codeSlice_at shardCode_ok (i := 256) rfl

theorem code_257 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[257]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 364], srcs := [PTX.Opnd.reg 746, PTX.Opnd.reg 745] } }) :=
  codeSlice_at shardCode_ok (i := 257) rfl

theorem code_258 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[258]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 747], srcs := [PTX.Opnd.reg 3913, PTX.Opnd.imm 3] } }) :=
  codeSlice_at shardCode_ok (i := 258) rfl

theorem code_259 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[259]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 365], srcs := [PTX.Opnd.reg 337, PTX.Opnd.reg 747] } }) :=
  codeSlice_at shardCode_ok (i := 259) rfl

theorem code_260 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[260]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 739], srcs := [PTX.Opnd.reg 365, PTX.Opnd.imm 80] } }) :=
  codeSlice_at shardCode_ok (i := 260) rfl

theorem code_261 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[261]? = some (
    { guard := none,
      op := PTX.Op.mbarWait 5329 739 0 (PTX.Opnd.reg 3914) true (PTX.MbarScope.cta) }) :=
  codeTable_at siteTable_ok (i := 63) rfl

theorem code_262 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[262]? = some (
    { guard := some (5329, false), op := PTX.Op.bra 264 true }) :=
  codeSlice_at shardCode_ok (i := 262) rfl

theorem code_263 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[263]? = some (
    { guard := none, op := PTX.Op.bra 261 true }) :=
  codeSlice_at shardCode_ok (i := 263) rfl

theorem code_264 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[264]? = some (
    { guard := some (52, false), op := PTX.Op.bra 270 false }) :=
  codeSlice_at shardCode_ok (i := 264) rfl

theorem code_265 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[265]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 748, some 53], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 64) rfl

theorem code_266 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[266]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 54],
          srcs := [PTX.Opnd.reg 53] } }) :=
  codeSlice_at shardCode_ok (i := 266) rfl

theorem code_267 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[267]? = some (
    { guard := some (54, false), op := PTX.Op.bra 270 false }) :=
  codeSlice_at shardCode_ok (i := 267) rfl

theorem code_268 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[268]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 749],
          srcs := [PTX.Opnd.imm 32768] } }) :=
  codeSlice_at shardCode_ok (i := 268) rfl

theorem code_269 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[269]? = some (
    { guard := none,
      op := PTX.Op.mbarArrive 365 32 (PTX.Opnd.reg 749) (PTX.Opnd.imm 1) false true
        (PTX.MbarScope.cta) (some 4072) }) :=
  codeTable_at siteTable_ok (i := 65) rfl

theorem code_270 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[270]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 750], srcs := [PTX.Opnd.reg 3913, PTX.Opnd.imm 14] } }) :=
  codeSlice_at shardCode_ok (i := 270) rfl

theorem code_271 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[271]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 366], srcs := [PTX.Opnd.reg 363, PTX.Opnd.reg 352] } }) :=
  codeSlice_at shardCode_ok (i := 271) rfl

theorem code_272 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[272]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 751], srcs := [PTX.Opnd.reg 365, PTX.Opnd.imm 32] } }) :=
  codeSlice_at shardCode_ok (i := 272) rfl

theorem code_273 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[273]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 367], srcs := [PTX.Opnd.reg 751, PTX.Opnd.imm (-16777217)] } }) :=
  codeSlice_at shardCode_ok (i := 273) rfl

theorem code_274 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[274]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 752, some 55], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 66) rfl

theorem code_275 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[275]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 368], srcs := [PTX.Opnd.reg 356, PTX.Opnd.reg 750] } }) :=
  codeSlice_at shardCode_ok (i := 275) rfl

theorem code_276 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[276]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 56],
          srcs := [PTX.Opnd.reg 55] } }) :=
  codeSlice_at shardCode_ok (i := 276) rfl

theorem code_277 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[277]? = some (
    { guard := some (56, false), op := PTX.Op.bra 283 false }) :=
  codeSlice_at shardCode_ok (i := 277) rfl

theorem code_278 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[278]? = some (
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 4073 (PTX.Opnd.reg 3943)) }) :=
  codeSlice_at shardCode_ok (i := 278) rfl

theorem code_279 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[279]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4074],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 279) rfl

theorem code_280 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[280]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 16, dsts := [some 313],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 280) rfl

theorem code_281 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[281]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 753],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 281) rfl

theorem code_282 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[282]? = some (
    { guard := none,
      op := PTX.Op.cpTensor true true 368 134144 (PTX.Opnd.reg 4073) [PTX.Opnd.reg 753, PTX.Opnd.reg
          366, PTX.Opnd.reg 3910, PTX.Opnd.reg 3909] 367 0 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 4074)) }) :=
  codeTable_at siteTable_ok (i := 67) rfl

theorem code_283 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[283]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 754, some 57], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 68) rfl

theorem code_284 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[284]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 58],
          srcs := [PTX.Opnd.reg 57] } }) :=
  codeSlice_at shardCode_ok (i := 284) rfl

theorem code_285 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[285]? = some (
    { guard := some (58, false), op := PTX.Op.bra 291 false }) :=
  codeSlice_at shardCode_ok (i := 285) rfl

theorem code_286 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[286]? = some (
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 4075 (PTX.Opnd.reg 3943)) }) :=
  codeSlice_at shardCode_ok (i := 286) rfl

theorem code_287 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[287]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4076],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 287) rfl

theorem code_288 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[288]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 16, dsts := [some 314],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 288) rfl

theorem code_289 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[289]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 755],
          srcs := [PTX.Opnd.imm 64] } }) :=
  codeSlice_at shardCode_ok (i := 289) rfl

theorem code_290 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[290]? = some (
    { guard := none,
      op := PTX.Op.cpTensor true true 368 142336 (PTX.Opnd.reg 4075) [PTX.Opnd.reg 755, PTX.Opnd.reg
          366, PTX.Opnd.reg 3910, PTX.Opnd.reg 3909] 367 0 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 4076)) }) :=
  codeTable_at siteTable_ok (i := 69) rfl

theorem code_291 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[291]? = some (
    { guard := none,
      op := PTX.Op.mbarWait 5330 756 0 (PTX.Opnd.reg 3915) true (PTX.MbarScope.cta) }) :=
  codeTable_at siteTable_ok (i := 70) rfl

theorem code_292 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[292]? = some (
    { guard := some (5330, false), op := PTX.Op.bra 294 true }) :=
  codeSlice_at shardCode_ok (i := 292) rfl

theorem code_293 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[293]? = some (
    { guard := none, op := PTX.Op.bra 291 true }) :=
  codeSlice_at shardCode_ok (i := 293) rfl

theorem code_294 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[294]? = some (
    { guard := some (52, false), op := PTX.Op.bra 300 false }) :=
  codeSlice_at shardCode_ok (i := 294) rfl

theorem code_295 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[295]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 757, some 59], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 71) rfl

theorem code_296 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[296]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 60],
          srcs := [PTX.Opnd.reg 59] } }) :=
  codeSlice_at shardCode_ok (i := 296) rfl

theorem code_297 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[297]? = some (
    { guard := some (60, false), op := PTX.Op.bra 300 false }) :=
  codeSlice_at shardCode_ok (i := 297) rfl

theorem code_298 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[298]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 758],
          srcs := [PTX.Opnd.imm 65536] } }) :=
  codeSlice_at shardCode_ok (i := 298) rfl

theorem code_299 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[299]? = some (
    { guard := none,
      op := PTX.Op.mbarArrive 337 0 (PTX.Opnd.reg 758) (PTX.Opnd.imm 1) false true
        (PTX.MbarScope.cta) (some 4077) }) :=
  codeTable_at siteTable_ok (i := 72) rfl

theorem code_300 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[300]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 759, some 61], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 73) rfl

theorem code_301 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[301]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 62],
          srcs := [PTX.Opnd.reg 61] } }) :=
  codeSlice_at shardCode_ok (i := 301) rfl

theorem code_302 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[302]? = some (
    { guard := some (62, false), op := PTX.Op.bra 308 false }) :=
  codeSlice_at shardCode_ok (i := 302) rfl

theorem code_303 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[303]? = some (
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 4078 (PTX.Opnd.reg 3944)) }) :=
  codeSlice_at shardCode_ok (i := 303) rfl

theorem code_304 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[304]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4079],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 304) rfl

theorem code_305 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[305]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 16, dsts := [some 315],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 305) rfl

theorem code_306 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[306]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 760],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 306) rfl

theorem code_307 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[307]? = some (
    { guard := none,
      op := PTX.Op.cpTensor true true 357 0 (PTX.Opnd.reg 4078) [PTX.Opnd.reg 760, PTX.Opnd.reg 364,
          PTX.Opnd.reg 3910, PTX.Opnd.reg 3909] 353 0 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 4079)) }) :=
  codeTable_at siteTable_ok (i := 74) rfl

theorem code_308 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[308]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 761, some 63], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 75) rfl

theorem code_309 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[309]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 64],
          srcs := [PTX.Opnd.reg 63] } }) :=
  codeSlice_at shardCode_ok (i := 309) rfl

theorem code_310 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[310]? = some (
    { guard := some (64, false), op := PTX.Op.bra 316 false }) :=
  codeSlice_at shardCode_ok (i := 310) rfl

theorem code_311 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[311]? = some (
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 4080 (PTX.Opnd.reg 3944)) }) :=
  codeSlice_at shardCode_ok (i := 311) rfl

theorem code_312 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[312]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4081],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 312) rfl

theorem code_313 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[313]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 16, dsts := [some 316],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 313) rfl

theorem code_314 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[314]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 762],
          srcs := [PTX.Opnd.imm 64] } }) :=
  codeSlice_at shardCode_ok (i := 314) rfl

theorem code_315 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[315]? = some (
    { guard := none,
      op := PTX.Op.cpTensor true true 358 0 (PTX.Opnd.reg 4080) [PTX.Opnd.reg 762, PTX.Opnd.reg 364,
          PTX.Opnd.reg 3910, PTX.Opnd.reg 3909] 353 0 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 4081)) }) :=
  codeTable_at siteTable_ok (i := 76) rfl

theorem code_316 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[316]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 763], srcs := [PTX.Opnd.reg 3913, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 316) rfl

theorem code_317 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[317]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 65], srcs := [PTX.Opnd.reg 763, PTX.Opnd.imm 6] } }) :=
  codeSlice_at shardCode_ok (i := 317) rfl

theorem code_318 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[318]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 369],
          srcs := [PTX.Opnd.imm 0, PTX.Opnd.reg 763, PTX.Opnd.reg 65] } }) :=
  codeSlice_at shardCode_ok (i := 318) rfl

theorem code_319 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[319]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 764], srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 65] } }) :=
  codeSlice_at shardCode_ok (i := 319) rfl

theorem code_320 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[320]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 772], srcs := [PTX.Opnd.reg 3914, PTX.Opnd.reg 764] } }) :=
  codeSlice_at shardCode_ok (i := 320) rfl

theorem code_321 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[321]? = some (
    { guard := none,
      op := PTX.Op.mbarWait 5331 830 0 (PTX.Opnd.reg 3915) true (PTX.MbarScope.cta) }) :=
  codeTable_at siteTable_ok (i := 77) rfl

theorem code_322 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[322]? = some (
    { guard := some (5331, false), op := PTX.Op.bra 324 true }) :=
  codeSlice_at shardCode_ok (i := 322) rfl

theorem code_323 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[323]? = some (
    { guard := none, op := PTX.Op.bra 321 true }) :=
  codeSlice_at shardCode_ok (i := 323) rfl

theorem code_324 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[324]? = some (
    { guard := some (52, false), op := PTX.Op.bra 330 false }) :=
  codeSlice_at shardCode_ok (i := 324) rfl

theorem code_325 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[325]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 765, some 66], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 78) rfl

theorem code_326 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[326]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 67],
          srcs := [PTX.Opnd.reg 66] } }) :=
  codeSlice_at shardCode_ok (i := 326) rfl

theorem code_327 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[327]? = some (
    { guard := some (67, false), op := PTX.Op.bra 330 false }) :=
  codeSlice_at shardCode_ok (i := 327) rfl

theorem code_328 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[328]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 766],
          srcs := [PTX.Opnd.imm 65536] } }) :=
  codeSlice_at shardCode_ok (i := 328) rfl

theorem code_329 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[329]? = some (
    { guard := none,
      op := PTX.Op.mbarArrive 354 0 (PTX.Opnd.reg 766) (PTX.Opnd.imm 1) false true
        (PTX.MbarScope.cta) (some 4082) }) :=
  codeTable_at siteTable_ok (i := 79) rfl

theorem code_330 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[330]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 370], srcs := [PTX.Opnd.reg 364, PTX.Opnd.imm 256] } }) :=
  codeSlice_at shardCode_ok (i := 330) rfl

theorem code_331 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[331]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 767, some 68], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 80) rfl

theorem code_332 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[332]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 69],
          srcs := [PTX.Opnd.reg 68] } }) :=
  codeSlice_at shardCode_ok (i := 332) rfl

theorem code_333 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[333]? = some (
    { guard := some (69, false), op := PTX.Op.bra 339 false }) :=
  codeSlice_at shardCode_ok (i := 333) rfl

theorem code_334 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[334]? = some (
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 4083 (PTX.Opnd.reg 3944)) }) :=
  codeSlice_at shardCode_ok (i := 334) rfl

theorem code_335 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[335]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4084],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 335) rfl

theorem code_336 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[336]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 16, dsts := [some 317],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 336) rfl

theorem code_337 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[337]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 768],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 337) rfl

theorem code_338 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[338]? = some (
    { guard := none,
      op := PTX.Op.cpTensor true true 359 0 (PTX.Opnd.reg 4083) [PTX.Opnd.reg 768, PTX.Opnd.reg 370,
          PTX.Opnd.reg 3910, PTX.Opnd.reg 3909] 355 0 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 4084)) }) :=
  codeTable_at siteTable_ok (i := 81) rfl

theorem code_339 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[339]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 769, some 70], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 82) rfl

theorem code_340 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[340]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 71],
          srcs := [PTX.Opnd.reg 70] } }) :=
  codeSlice_at shardCode_ok (i := 340) rfl

theorem code_341 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[341]? = some (
    { guard := some (71, false), op := PTX.Op.bra 347 false }) :=
  codeSlice_at shardCode_ok (i := 341) rfl

theorem code_342 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[342]? = some (
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 4085 (PTX.Opnd.reg 3944)) }) :=
  codeSlice_at shardCode_ok (i := 342) rfl

theorem code_343 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[343]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4086],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 343) rfl

theorem code_344 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[344]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 16, dsts := [some 318],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 344) rfl

theorem code_345 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[345]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 770],
          srcs := [PTX.Opnd.imm 64] } }) :=
  codeSlice_at shardCode_ok (i := 345) rfl

theorem code_346 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[346]? = some (
    { guard := none,
      op := PTX.Op.cpTensor true true 360 0 (PTX.Opnd.reg 4085) [PTX.Opnd.reg 770, PTX.Opnd.reg 370,
          PTX.Opnd.reg 3910, PTX.Opnd.reg 3909] 355 0 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 4086)) }) :=
  codeTable_at siteTable_ok (i := 83) rfl

theorem code_347 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[347]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3915], srcs := [PTX.Opnd.reg 3915, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 347) rfl

theorem code_348 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[348]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 773], srcs := [PTX.Opnd.reg 369, PTX.Opnd.imm 3] } }) :=
  codeSlice_at shardCode_ok (i := 348) rfl

theorem code_349 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[349]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 371], srcs := [PTX.Opnd.reg 337, PTX.Opnd.reg 773] } }) :=
  codeSlice_at shardCode_ok (i := 349) rfl

theorem code_350 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[350]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 771], srcs := [PTX.Opnd.reg 371, PTX.Opnd.imm 80] } }) :=
  codeSlice_at shardCode_ok (i := 350) rfl

theorem code_351 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[351]? = some (
    { guard := none,
      op := PTX.Op.mbarWait 5332 771 0 (PTX.Opnd.reg 772) true (PTX.MbarScope.cta) }) :=
  codeTable_at siteTable_ok (i := 84) rfl

theorem code_352 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[352]? = some (
    { guard := some (5332, false), op := PTX.Op.bra 354 true }) :=
  codeSlice_at shardCode_ok (i := 352) rfl

theorem code_353 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[353]? = some (
    { guard := none, op := PTX.Op.bra 351 true }) :=
  codeSlice_at shardCode_ok (i := 353) rfl

theorem code_354 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[354]? = some (
    { guard := some (52, false), op := PTX.Op.bra 360 false }) :=
  codeSlice_at shardCode_ok (i := 354) rfl

theorem code_355 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[355]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 774, some 72], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 85) rfl

theorem code_356 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[356]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 73],
          srcs := [PTX.Opnd.reg 72] } }) :=
  codeSlice_at shardCode_ok (i := 356) rfl

theorem code_357 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[357]? = some (
    { guard := some (73, false), op := PTX.Op.bra 360 false }) :=
  codeSlice_at shardCode_ok (i := 357) rfl

theorem code_358 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[358]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 775],
          srcs := [PTX.Opnd.imm 32768] } }) :=
  codeSlice_at shardCode_ok (i := 358) rfl

theorem code_359 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[359]? = some (
    { guard := none,
      op := PTX.Op.mbarArrive 371 32 (PTX.Opnd.reg 775) (PTX.Opnd.imm 1) false true
        (PTX.MbarScope.cta) (some 4087) }) :=
  codeTable_at siteTable_ok (i := 86) rfl

theorem code_360 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[360]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 776, some 74], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 87) rfl

theorem code_361 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[361]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 75],
          srcs := [PTX.Opnd.reg 74] } }) :=
  codeSlice_at shardCode_ok (i := 361) rfl

theorem code_362 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[362]? = some (
    { guard := some (75, false), op := PTX.Op.bra 371 false }) :=
  codeSlice_at shardCode_ok (i := 362) rfl

theorem code_363 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[363]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 777], srcs := [PTX.Opnd.reg 369, PTX.Opnd.imm 14] } }) :=
  codeSlice_at shardCode_ok (i := 363) rfl

theorem code_364 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[364]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 778], srcs := [PTX.Opnd.reg 371, PTX.Opnd.imm 32] } }) :=
  codeSlice_at shardCode_ok (i := 364) rfl

theorem code_365 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[365]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 779], srcs := [PTX.Opnd.reg 778, PTX.Opnd.imm (-16777217)] } }) :=
  codeSlice_at shardCode_ok (i := 365) rfl

theorem code_366 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[366]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 780], srcs := [PTX.Opnd.reg 356, PTX.Opnd.reg 777] } }) :=
  codeSlice_at shardCode_ok (i := 366) rfl

theorem code_367 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[367]? = some (
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 4088 (PTX.Opnd.reg 3942)) }) :=
  codeSlice_at shardCode_ok (i := 367) rfl

theorem code_368 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[368]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4089],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 368) rfl

theorem code_369 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[369]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 16, dsts := [some 319],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 369) rfl

theorem code_370 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[370]? = some (
    { guard := none,
      op := PTX.Op.cpTensor true true 780 134144 (PTX.Opnd.reg 4088) [PTX.Opnd.reg 363, PTX.Opnd.reg
          352, PTX.Opnd.reg 3910, PTX.Opnd.reg 3909] 779 0 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 4089)) }) :=
  codeTable_at siteTable_ok (i := 88) rfl

theorem code_371 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[371]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 76], srcs := [PTX.Opnd.reg 350, PTX.Opnd.imm 2] } }) :=
  codeSlice_at shardCode_ok (i := 371) rfl

theorem code_372 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[372]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 781], srcs := [PTX.Opnd.reg 369, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 372) rfl

theorem code_373 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[373]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 77], srcs := [PTX.Opnd.reg 781, PTX.Opnd.imm 6] } }) :=
  codeSlice_at shardCode_ok (i := 373) rfl

theorem code_374 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[374]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3913],
          srcs := [PTX.Opnd.imm 0, PTX.Opnd.reg 781, PTX.Opnd.reg 77] } }) :=
  codeSlice_at shardCode_ok (i := 374) rfl

theorem code_375 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[375]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 782], srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 77] } }) :=
  codeSlice_at shardCode_ok (i := 375) rfl

theorem code_376 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[376]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3914], srcs := [PTX.Opnd.reg 772, PTX.Opnd.reg 782] } }) :=
  codeSlice_at shardCode_ok (i := 376) rfl

theorem code_377 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[377]? = some (
    { guard := some (76, false), op := PTX.Op.bra 450 false }) :=
  codeSlice_at shardCode_ok (i := 377) rfl

theorem code_378 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[378]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 3912],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 378) rfl

theorem code_379 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[379]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 784], srcs := [PTX.Opnd.reg 3913, PTX.Opnd.imm 3] } }) :=
  codeSlice_at shardCode_ok (i := 379) rfl

theorem code_380 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[380]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 372], srcs := [PTX.Opnd.reg 337, PTX.Opnd.reg 784] } }) :=
  codeSlice_at shardCode_ok (i := 380) rfl

theorem code_381 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[381]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 783], srcs := [PTX.Opnd.reg 372, PTX.Opnd.imm 80] } }) :=
  codeSlice_at shardCode_ok (i := 381) rfl

theorem code_382 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[382]? = some (
    { guard := none,
      op := PTX.Op.mbarWait 5333 783 0 (PTX.Opnd.reg 3914) true (PTX.MbarScope.cta) }) :=
  codeTable_at siteTable_ok (i := 89) rfl

theorem code_383 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[383]? = some (
    { guard := some (5333, false), op := PTX.Op.bra 385 true }) :=
  codeSlice_at shardCode_ok (i := 383) rfl

theorem code_384 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[384]? = some (
    { guard := none, op := PTX.Op.bra 382 true }) :=
  codeSlice_at shardCode_ok (i := 384) rfl

theorem code_385 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[385]? = some (
    { guard := some (52, false), op := PTX.Op.bra 391 false }) :=
  codeSlice_at shardCode_ok (i := 385) rfl

theorem code_386 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[386]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 785, some 78], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 90) rfl

theorem code_387 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[387]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 79],
          srcs := [PTX.Opnd.reg 78] } }) :=
  codeSlice_at shardCode_ok (i := 387) rfl

theorem code_388 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[388]? = some (
    { guard := some (79, false), op := PTX.Op.bra 391 false }) :=
  codeSlice_at shardCode_ok (i := 388) rfl

theorem code_389 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[389]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 786],
          srcs := [PTX.Opnd.imm 32768] } }) :=
  codeSlice_at shardCode_ok (i := 389) rfl

theorem code_390 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[390]? = some (
    { guard := none,
      op := PTX.Op.mbarArrive 372 32 (PTX.Opnd.reg 786) (PTX.Opnd.imm 1) false true
        (PTX.MbarScope.cta) (some 4090) }) :=
  codeTable_at siteTable_ok (i := 91) rfl

theorem code_391 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[391]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 787], srcs := [PTX.Opnd.reg 3913, PTX.Opnd.imm 14] } }) :=
  codeSlice_at shardCode_ok (i := 391) rfl

theorem code_392 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[392]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 788], srcs := [PTX.Opnd.reg 362, PTX.Opnd.reg 3912] } }) :=
  codeSlice_at shardCode_ok (i := 392) rfl

theorem code_393 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[393]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 373], srcs := [PTX.Opnd.reg 788, PTX.Opnd.imm 7] } }) :=
  codeSlice_at shardCode_ok (i := 393) rfl

theorem code_394 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[394]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 374], srcs := [PTX.Opnd.reg 373, PTX.Opnd.reg 363] } }) :=
  codeSlice_at shardCode_ok (i := 394) rfl

theorem code_395 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[395]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 789], srcs := [PTX.Opnd.reg 372, PTX.Opnd.imm 32] } }) :=
  codeSlice_at shardCode_ok (i := 395) rfl

theorem code_396 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[396]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 375], srcs := [PTX.Opnd.reg 789, PTX.Opnd.imm (-16777217)] } }) :=
  codeSlice_at shardCode_ok (i := 396) rfl

theorem code_397 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[397]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 790, some 80], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 92) rfl

theorem code_398 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[398]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 376], srcs := [PTX.Opnd.reg 356, PTX.Opnd.reg 787] } }) :=
  codeSlice_at shardCode_ok (i := 398) rfl

theorem code_399 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[399]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 81],
          srcs := [PTX.Opnd.reg 80] } }) :=
  codeSlice_at shardCode_ok (i := 399) rfl

theorem code_400 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[400]? = some (
    { guard := some (81, false), op := PTX.Op.bra 406 false }) :=
  codeSlice_at shardCode_ok (i := 400) (by kernel_rfl)

theorem code_401 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[401]? = some (
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 4091 (PTX.Opnd.reg 3943)) }) :=
  codeSlice_at shardCode_ok (i := 401) (by kernel_rfl)

theorem code_402 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[402]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4092],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 402) (by kernel_rfl)

theorem code_403 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[403]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 16, dsts := [some 320],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 403) (by kernel_rfl)

theorem code_404 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[404]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 791],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 404) (by kernel_rfl)

theorem code_405 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[405]? = some (
    { guard := none,
      op := PTX.Op.cpTensor true true 376 134144 (PTX.Opnd.reg 4091) [PTX.Opnd.reg 791, PTX.Opnd.reg
          374, PTX.Opnd.reg 3910, PTX.Opnd.reg 3909] 375 0 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 4092)) }) :=
  codeTable_at siteTable_ok (i := 93) rfl

theorem code_406 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[406]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 792, some 82], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 94) rfl

theorem code_407 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[407]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 83],
          srcs := [PTX.Opnd.reg 82] } }) :=
  codeSlice_at shardCode_ok (i := 407) (by kernel_rfl)

theorem code_408 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[408]? = some (
    { guard := some (83, false), op := PTX.Op.bra 414 false }) :=
  codeSlice_at shardCode_ok (i := 408) (by kernel_rfl)

theorem code_409 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[409]? = some (
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 4093 (PTX.Opnd.reg 3943)) }) :=
  codeSlice_at shardCode_ok (i := 409) (by kernel_rfl)

theorem code_410 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[410]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4094],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 410) (by kernel_rfl)

theorem code_411 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[411]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 16, dsts := [some 321],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 411) (by kernel_rfl)

theorem code_412 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[412]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 793],
          srcs := [PTX.Opnd.imm 64] } }) :=
  codeSlice_at shardCode_ok (i := 412) (by kernel_rfl)

theorem code_413 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[413]? = some (
    { guard := none,
      op := PTX.Op.cpTensor true true 376 142336 (PTX.Opnd.reg 4093) [PTX.Opnd.reg 793, PTX.Opnd.reg
          374, PTX.Opnd.reg 3910, PTX.Opnd.reg 3909] 375 0 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 4094)) }) :=
  codeTable_at siteTable_ok (i := 95) rfl

theorem code_414 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[414]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 796], srcs := [PTX.Opnd.reg 3913, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 414) (by kernel_rfl)

theorem code_415 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[415]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 84], srcs := [PTX.Opnd.reg 796, PTX.Opnd.imm 6] } }) :=
  codeSlice_at shardCode_ok (i := 415) (by kernel_rfl)

theorem code_416 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[416]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 377],
          srcs := [PTX.Opnd.imm 0, PTX.Opnd.reg 796, PTX.Opnd.reg 84] } }) :=
  codeSlice_at shardCode_ok (i := 416) (by kernel_rfl)

theorem code_417 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[417]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 797], srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 84] } }) :=
  codeSlice_at shardCode_ok (i := 417) (by kernel_rfl)

theorem code_418 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[418]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 795], srcs := [PTX.Opnd.reg 3914, PTX.Opnd.reg 797] } }) :=
  codeSlice_at shardCode_ok (i := 418) (by kernel_rfl)

theorem code_419 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[419]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 798], srcs := [PTX.Opnd.reg 377, PTX.Opnd.imm 3] } }) :=
  codeSlice_at shardCode_ok (i := 419) (by kernel_rfl)

theorem code_420 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[420]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 378], srcs := [PTX.Opnd.reg 337, PTX.Opnd.reg 798] } }) :=
  codeSlice_at shardCode_ok (i := 420) (by kernel_rfl)

theorem code_421 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[421]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 794], srcs := [PTX.Opnd.reg 378, PTX.Opnd.imm 80] } }) :=
  codeSlice_at shardCode_ok (i := 421) (by kernel_rfl)

theorem code_422 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[422]? = some (
    { guard := none,
      op := PTX.Op.mbarWait 5334 794 0 (PTX.Opnd.reg 795) true (PTX.MbarScope.cta) }) :=
  codeTable_at siteTable_ok (i := 96) rfl

theorem code_423 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[423]? = some (
    { guard := some (5334, false), op := PTX.Op.bra 425 true }) :=
  codeSlice_at shardCode_ok (i := 423) (by kernel_rfl)

theorem code_424 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[424]? = some (
    { guard := none, op := PTX.Op.bra 422 true }) :=
  codeSlice_at shardCode_ok (i := 424) (by kernel_rfl)

theorem code_425 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[425]? = some (
    { guard := some (52, false), op := PTX.Op.bra 431 false }) :=
  codeSlice_at shardCode_ok (i := 425) (by kernel_rfl)

theorem code_426 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[426]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 799, some 85], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 97) rfl

theorem code_427 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[427]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 86],
          srcs := [PTX.Opnd.reg 85] } }) :=
  codeSlice_at shardCode_ok (i := 427) (by kernel_rfl)

theorem code_428 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[428]? = some (
    { guard := some (86, false), op := PTX.Op.bra 431 false }) :=
  codeSlice_at shardCode_ok (i := 428) (by kernel_rfl)

theorem code_429 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[429]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 800],
          srcs := [PTX.Opnd.imm 32768] } }) :=
  codeSlice_at shardCode_ok (i := 429) (by kernel_rfl)

theorem code_430 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[430]? = some (
    { guard := none,
      op := PTX.Op.mbarArrive 378 32 (PTX.Opnd.reg 800) (PTX.Opnd.imm 1) false true
        (PTX.MbarScope.cta) (some 4095) }) :=
  codeTable_at siteTable_ok (i := 98) rfl

theorem code_431 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[431]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 801, some 87], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 99) rfl

theorem code_432 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[432]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 88],
          srcs := [PTX.Opnd.reg 87] } }) :=
  codeSlice_at shardCode_ok (i := 432) (by kernel_rfl)

theorem code_433 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[433]? = some (
    { guard := some (88, false), op := PTX.Op.bra 442 false }) :=
  codeSlice_at shardCode_ok (i := 433) (by kernel_rfl)

theorem code_434 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[434]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 802], srcs := [PTX.Opnd.reg 377, PTX.Opnd.imm 14] } }) :=
  codeSlice_at shardCode_ok (i := 434) (by kernel_rfl)

theorem code_435 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[435]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 803], srcs := [PTX.Opnd.reg 378, PTX.Opnd.imm 32] } }) :=
  codeSlice_at shardCode_ok (i := 435) (by kernel_rfl)

theorem code_436 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[436]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 804], srcs := [PTX.Opnd.reg 803, PTX.Opnd.imm (-16777217)] } }) :=
  codeSlice_at shardCode_ok (i := 436) (by kernel_rfl)

theorem code_437 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[437]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 805], srcs := [PTX.Opnd.reg 356, PTX.Opnd.reg 802] } }) :=
  codeSlice_at shardCode_ok (i := 437) (by kernel_rfl)

theorem code_438 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[438]? = some (
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 4096 (PTX.Opnd.reg 3942)) }) :=
  codeSlice_at shardCode_ok (i := 438) (by kernel_rfl)

theorem code_439 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[439]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4097],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 439) (by kernel_rfl)

theorem code_440 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[440]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 16, dsts := [some 322],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 440) (by kernel_rfl)

theorem code_441 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[441]? = some (
    { guard := none,
      op := PTX.Op.cpTensor true true 805 134144 (PTX.Opnd.reg 4096) [PTX.Opnd.reg 363, PTX.Opnd.reg
          373, PTX.Opnd.reg 3910, PTX.Opnd.reg 3909] 804 0 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 4097)) }) :=
  codeTable_at siteTable_ok (i := 100) rfl

theorem code_442 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[442]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 806], srcs := [PTX.Opnd.reg 377, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 442) (by kernel_rfl)

theorem code_443 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[443]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 89], srcs := [PTX.Opnd.reg 806, PTX.Opnd.imm 6] } }) :=
  codeSlice_at shardCode_ok (i := 443) (by kernel_rfl)

theorem code_444 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[444]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3913],
          srcs := [PTX.Opnd.imm 0, PTX.Opnd.reg 806, PTX.Opnd.reg 89] } }) :=
  codeSlice_at shardCode_ok (i := 444) (by kernel_rfl)

theorem code_445 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[445]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 807], srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 89] } }) :=
  codeSlice_at shardCode_ok (i := 445) (by kernel_rfl)

theorem code_446 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[446]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3914], srcs := [PTX.Opnd.reg 795, PTX.Opnd.reg 807] } }) :=
  codeSlice_at shardCode_ok (i := 446) (by kernel_rfl)

theorem code_447 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[447]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3912], srcs := [PTX.Opnd.reg 3912, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 447) (by kernel_rfl)

theorem code_448 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[448]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 90], srcs := [PTX.Opnd.reg 3912, PTX.Opnd.reg 351] } }) :=
  codeSlice_at shardCode_ok (i := 448) (by kernel_rfl)

theorem code_449 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[449]? = some (
    { guard := some (90, false), op := PTX.Op.bra 379 false }) :=
  codeSlice_at shardCode_ok (i := 449) (by kernel_rfl)

theorem code_450 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[450]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3908], srcs := [PTX.Opnd.reg 3908, PTX.Opnd.reg 361] } }) :=
  codeSlice_at shardCode_ok (i := 450) (by kernel_rfl)

theorem code_451 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[451]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.hi), ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 808], srcs := [PTX.Opnd.reg 3908, PTX.Opnd.reg 667] } }) :=
  codeSlice_at shardCode_ok (i := 451) (by kernel_rfl)

theorem code_452 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[452]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 809], srcs := [PTX.Opnd.reg 3908, PTX.Opnd.reg 808] } }) :=
  codeSlice_at shardCode_ok (i := 452) (by kernel_rfl)

theorem code_453 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[453]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 810], srcs := [PTX.Opnd.reg 809, PTX.Opnd.reg 344] } }) :=
  codeSlice_at shardCode_ok (i := 453) (by kernel_rfl)

theorem code_454 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[454]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 811], srcs := [PTX.Opnd.reg 810, PTX.Opnd.reg 808] } }) :=
  codeSlice_at shardCode_ok (i := 454) (by kernel_rfl)

theorem code_455 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[455]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 812], srcs := [PTX.Opnd.reg 811, PTX.Opnd.reg 345] } }) :=
  codeSlice_at shardCode_ok (i := 455) (by kernel_rfl)

theorem code_456 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[456]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 813], srcs := [PTX.Opnd.reg 812, PTX.Opnd.reg 666] } }) :=
  codeSlice_at shardCode_ok (i := 456) (by kernel_rfl)

theorem code_457 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[457]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3911], srcs := [PTX.Opnd.reg 3908, PTX.Opnd.reg 813] } }) :=
  codeSlice_at shardCode_ok (i := 457) (by kernel_rfl)

theorem code_458 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[458]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.hi), ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 814], srcs := [PTX.Opnd.reg 812, PTX.Opnd.reg 669] } }) :=
  codeSlice_at shardCode_ok (i := 458) (by kernel_rfl)

theorem code_459 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[459]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 815], srcs := [PTX.Opnd.reg 812, PTX.Opnd.reg 814] } }) :=
  codeSlice_at shardCode_ok (i := 459) (by kernel_rfl)

theorem code_460 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[460]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 816], srcs := [PTX.Opnd.reg 815, PTX.Opnd.reg 348] } }) :=
  codeSlice_at shardCode_ok (i := 460) (by kernel_rfl)

theorem code_461 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[461]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 817], srcs := [PTX.Opnd.reg 816, PTX.Opnd.reg 814] } }) :=
  codeSlice_at shardCode_ok (i := 461) (by kernel_rfl)

theorem code_462 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[462]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 3909], srcs := [PTX.Opnd.reg 817, PTX.Opnd.reg 349] } }) :=
  codeSlice_at shardCode_ok (i := 462) (by kernel_rfl)

theorem code_463 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[463]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 818], srcs := [PTX.Opnd.reg 3909, PTX.Opnd.reg 668] } }) :=
  codeSlice_at shardCode_ok (i := 463) (by kernel_rfl)

theorem code_464 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[464]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3910], srcs := [PTX.Opnd.reg 812, PTX.Opnd.reg 818] } }) :=
  codeSlice_at shardCode_ok (i := 464) (by kernel_rfl)

theorem code_465 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[465]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 91],
          srcs := [PTX.Opnd.reg 3908, PTX.Opnd.reg 3903] } }) :=
  codeSlice_at shardCode_ok (i := 465) (by kernel_rfl)

theorem code_466 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[466]? = some (
    { guard := some (91, false), op := PTX.Op.bra 248 false }) :=
  codeSlice_at shardCode_ok (i := 466) (by kernel_rfl)

theorem code_467 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[467]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 92], srcs := [PTX.Opnd.reg 338, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 467) (by kernel_rfl)

theorem code_468 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[468]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 831], srcs := [PTX.Opnd.reg 3913, PTX.Opnd.imm 3] } }) :=
  codeSlice_at shardCode_ok (i := 468) (by kernel_rfl)

theorem code_469 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[469]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 832], srcs := [PTX.Opnd.reg 337, PTX.Opnd.reg 831] } }) :=
  codeSlice_at shardCode_ok (i := 469) (by kernel_rfl)

theorem code_470 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[470]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 819], srcs := [PTX.Opnd.reg 832, PTX.Opnd.imm 80] } }) :=
  codeSlice_at shardCode_ok (i := 470) (by kernel_rfl)

theorem code_471 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[471]? = some (
    { guard := none,
      op := PTX.Op.mbarWait 5335 819 0 (PTX.Opnd.reg 3914) true (PTX.MbarScope.cta) }) :=
  codeTable_at siteTable_ok (i := 101) rfl

theorem code_472 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[472]? = some (
    { guard := some (5335, false), op := PTX.Op.bra 474 true }) :=
  codeSlice_at shardCode_ok (i := 472) (by kernel_rfl)

theorem code_473 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[473]? = some (
    { guard := none, op := PTX.Op.bra 471 true }) :=
  codeSlice_at shardCode_ok (i := 473) (by kernel_rfl)

theorem code_474 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[474]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 833], srcs := [PTX.Opnd.reg 3913, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 474) (by kernel_rfl)

theorem code_475 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[475]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 93], srcs := [PTX.Opnd.reg 833, PTX.Opnd.imm 6] } }) :=
  codeSlice_at shardCode_ok (i := 475) (by kernel_rfl)

theorem code_476 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[476]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 834],
          srcs := [PTX.Opnd.imm 0, PTX.Opnd.reg 833, PTX.Opnd.reg 93] } }) :=
  codeSlice_at shardCode_ok (i := 476) (by kernel_rfl)

theorem code_477 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[477]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 835], srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 93] } }) :=
  codeSlice_at shardCode_ok (i := 477) (by kernel_rfl)

theorem code_478 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[478]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 821], srcs := [PTX.Opnd.reg 3914, PTX.Opnd.reg 835] } }) :=
  codeSlice_at shardCode_ok (i := 478) (by kernel_rfl)

theorem code_479 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[479]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 836], srcs := [PTX.Opnd.reg 834, PTX.Opnd.imm 3] } }) :=
  codeSlice_at shardCode_ok (i := 479) (by kernel_rfl)

theorem code_480 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[480]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 837], srcs := [PTX.Opnd.reg 337, PTX.Opnd.reg 836] } }) :=
  codeSlice_at shardCode_ok (i := 480) (by kernel_rfl)

theorem code_481 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[481]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 820], srcs := [PTX.Opnd.reg 837, PTX.Opnd.imm 80] } }) :=
  codeSlice_at shardCode_ok (i := 481) (by kernel_rfl)

theorem code_482 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[482]? = some (
    { guard := none,
      op := PTX.Op.mbarWait 5336 820 0 (PTX.Opnd.reg 821) true (PTX.MbarScope.cta) }) :=
  codeTable_at siteTable_ok (i := 102) rfl

theorem code_483 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[483]? = some (
    { guard := some (5336, false), op := PTX.Op.bra 485 true }) :=
  codeSlice_at shardCode_ok (i := 483) (by kernel_rfl)

theorem code_484 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[484]? = some (
    { guard := none, op := PTX.Op.bra 482 true }) :=
  codeSlice_at shardCode_ok (i := 484) (by kernel_rfl)

theorem code_485 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[485]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 838], srcs := [PTX.Opnd.reg 834, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 485) (by kernel_rfl)

theorem code_486 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[486]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 94], srcs := [PTX.Opnd.reg 838, PTX.Opnd.imm 6] } }) :=
  codeSlice_at shardCode_ok (i := 486) (by kernel_rfl)

theorem code_487 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[487]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 839],
          srcs := [PTX.Opnd.imm 0, PTX.Opnd.reg 838, PTX.Opnd.reg 94] } }) :=
  codeSlice_at shardCode_ok (i := 487) (by kernel_rfl)

theorem code_488 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[488]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 840], srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 94] } }) :=
  codeSlice_at shardCode_ok (i := 488) (by kernel_rfl)

theorem code_489 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[489]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 823], srcs := [PTX.Opnd.reg 821, PTX.Opnd.reg 840] } }) :=
  codeSlice_at shardCode_ok (i := 489) (by kernel_rfl)

theorem code_490 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[490]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 841], srcs := [PTX.Opnd.reg 839, PTX.Opnd.imm 3] } }) :=
  codeSlice_at shardCode_ok (i := 490) (by kernel_rfl)

theorem code_491 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[491]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 842], srcs := [PTX.Opnd.reg 337, PTX.Opnd.reg 841] } }) :=
  codeSlice_at shardCode_ok (i := 491) (by kernel_rfl)

theorem code_492 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[492]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 822], srcs := [PTX.Opnd.reg 842, PTX.Opnd.imm 80] } }) :=
  codeSlice_at shardCode_ok (i := 492) (by kernel_rfl)

theorem code_493 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[493]? = some (
    { guard := none,
      op := PTX.Op.mbarWait 5337 822 0 (PTX.Opnd.reg 823) true (PTX.MbarScope.cta) }) :=
  codeTable_at siteTable_ok (i := 103) rfl

theorem code_494 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[494]? = some (
    { guard := some (5337, false), op := PTX.Op.bra 496 true }) :=
  codeSlice_at shardCode_ok (i := 494) (by kernel_rfl)

theorem code_495 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[495]? = some (
    { guard := none, op := PTX.Op.bra 493 true }) :=
  codeSlice_at shardCode_ok (i := 495) (by kernel_rfl)

theorem code_496 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[496]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 843], srcs := [PTX.Opnd.reg 839, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 496) (by kernel_rfl)

theorem code_497 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[497]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 95], srcs := [PTX.Opnd.reg 843, PTX.Opnd.imm 6] } }) :=
  codeSlice_at shardCode_ok (i := 497) (by kernel_rfl)

theorem code_498 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[498]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 844],
          srcs := [PTX.Opnd.imm 0, PTX.Opnd.reg 843, PTX.Opnd.reg 95] } }) :=
  codeSlice_at shardCode_ok (i := 498) (by kernel_rfl)

theorem code_499 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[499]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 845], srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 95] } }) :=
  codeSlice_at shardCode_ok (i := 499) (by kernel_rfl)

theorem code_500 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[500]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 825], srcs := [PTX.Opnd.reg 823, PTX.Opnd.reg 845] } }) :=
  codeSlice_at shardCode_ok (i := 500) (by kernel_rfl)

theorem code_501 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[501]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 846], srcs := [PTX.Opnd.reg 844, PTX.Opnd.imm 3] } }) :=
  codeSlice_at shardCode_ok (i := 501) (by kernel_rfl)

theorem code_502 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[502]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 847], srcs := [PTX.Opnd.reg 337, PTX.Opnd.reg 846] } }) :=
  codeSlice_at shardCode_ok (i := 502) (by kernel_rfl)

theorem code_503 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[503]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 824], srcs := [PTX.Opnd.reg 847, PTX.Opnd.imm 80] } }) :=
  codeSlice_at shardCode_ok (i := 503) (by kernel_rfl)

theorem code_504 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[504]? = some (
    { guard := none,
      op := PTX.Op.mbarWait 5338 824 0 (PTX.Opnd.reg 825) true (PTX.MbarScope.cta) }) :=
  codeTable_at siteTable_ok (i := 104) rfl

theorem code_505 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[505]? = some (
    { guard := some (5338, false), op := PTX.Op.bra 507 true }) :=
  codeSlice_at shardCode_ok (i := 505) (by kernel_rfl)

theorem code_506 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[506]? = some (
    { guard := none, op := PTX.Op.bra 504 true }) :=
  codeSlice_at shardCode_ok (i := 506) (by kernel_rfl)

theorem code_507 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[507]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 848], srcs := [PTX.Opnd.reg 844, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 507) (by kernel_rfl)

theorem code_508 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[508]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 96], srcs := [PTX.Opnd.reg 848, PTX.Opnd.imm 6] } }) :=
  codeSlice_at shardCode_ok (i := 508) (by kernel_rfl)

theorem code_509 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[509]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 849],
          srcs := [PTX.Opnd.imm 0, PTX.Opnd.reg 848, PTX.Opnd.reg 96] } }) :=
  codeSlice_at shardCode_ok (i := 509) (by kernel_rfl)

theorem code_510 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[510]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 850], srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 96] } }) :=
  codeSlice_at shardCode_ok (i := 510) (by kernel_rfl)

theorem code_511 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[511]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 827], srcs := [PTX.Opnd.reg 825, PTX.Opnd.reg 850] } }) :=
  codeSlice_at shardCode_ok (i := 511) (by kernel_rfl)

abbrev code_shfl_0 := code_12
abbrev code_shfl_1 := code_21
abbrev code_shfl_2 := code_22
abbrev code_elect_0 := code_38
abbrev code_mbarInit_0 := code_42
abbrev code_fenceMbarInit_0 := code_44
abbrev code_elect_1 := code_46
abbrev code_elect_2 := code_55
abbrev code_shfl_3 := code_63
abbrev code_elect_3 := code_75
abbrev code_elect_4 := code_88
abbrev code_elect_5 := code_98
abbrev code_elect_6 := code_107
abbrev code_elect_7 := code_123
abbrev code_elect_8 := code_132
abbrev code_elect_9 := code_138
abbrev code_elect_10 := code_146
abbrev code_elect_11 := code_152
abbrev code_elect_12 := code_162
abbrev code_elect_13 := code_168
abbrev code_elect_14 := code_177
abbrev code_fenceMbarInit_1 := code_183
abbrev code_clusterArrive_0 := code_184
abbrev code_clusterWait_0 := code_185
abbrev code_setMaxReg_0 := code_191
abbrev code_setMaxReg_1 := code_194
abbrev code_shfl_4 := code_249
abbrev code_mbarWait_0 := code_261
abbrev code_elect_15 := code_265
abbrev code_mbarArrive_0 := code_269
abbrev code_elect_16 := code_274
abbrev code_tensorCopy_0 := code_282
abbrev code_elect_17 := code_283
abbrev code_tensorCopy_1 := code_290
abbrev code_mbarWait_1 := code_291
abbrev code_elect_18 := code_295
abbrev code_mbarArrive_1 := code_299
abbrev code_elect_19 := code_300
abbrev code_tensorCopy_2 := code_307
abbrev code_elect_20 := code_308
abbrev code_tensorCopy_3 := code_315
abbrev code_mbarWait_2 := code_321
abbrev code_elect_21 := code_325
abbrev code_mbarArrive_2 := code_329
abbrev code_elect_22 := code_331
abbrev code_tensorCopy_4 := code_338
abbrev code_elect_23 := code_339
abbrev code_tensorCopy_5 := code_346
abbrev code_mbarWait_3 := code_351
abbrev code_elect_24 := code_355
abbrev code_mbarArrive_3 := code_359
abbrev code_elect_25 := code_360
abbrev code_tensorCopy_6 := code_370
abbrev code_mbarWait_4 := code_382
abbrev code_elect_26 := code_386
abbrev code_mbarArrive_4 := code_390
abbrev code_elect_27 := code_397
abbrev code_tensorCopy_7 := code_405
abbrev code_elect_28 := code_406
abbrev code_tensorCopy_8 := code_413
abbrev code_mbarWait_5 := code_422
abbrev code_elect_29 := code_426
abbrev code_mbarArrive_5 := code_430
abbrev code_elect_30 := code_431
abbrev code_tensorCopy_9 := code_441
abbrev code_mbarWait_6 := code_471
abbrev code_mbarWait_7 := code_482
abbrev code_mbarWait_8 := code_493
abbrev code_mbarWait_9 := code_504

end PTX.Kernels.FlashAttn4Fwd.Flow

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Cert.Shard0

@[expose] public section

namespace PTX.Kernels.Fp16Gemm8192.Flow
open PTX PTX.V5.Cert PTX.Kernels.Fp16Gemm8192.Proof.Shard0

theorem code_0 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[0]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 896],
          srcs := [PTX.Opnd.paramSym "gemm_kernel_param_0"] } } :=
  codeSlice_at shardCode_ok (i := 0) (by kernel_rfl)

theorem code_1 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 895],
          srcs := [PTX.Opnd.paramSym "gemm_kernel_param_1"] } } :=
  codeSlice_at shardCode_ok (i := 1) (by kernel_rfl)

theorem code_2 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[2]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 894],
          srcs := [PTX.Opnd.paramSym "gemm_kernel_param_2"] } } :=
  codeSlice_at shardCode_ok (i := 2) (by kernel_rfl)

theorem code_3 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[3]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 47],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.tid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 3) (by kernel_rfl)

theorem code_4 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[4]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 55], srcs := [PTX.Opnd.reg 47, PTX.Opnd.imm 5] } } :=
  codeSlice_at shardCode_ok (i := 4) (by kernel_rfl)

theorem code_5 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[5]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 48, some 1], srcs := [PTX.Opnd.reg 55, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 5) (by kernel_rfl)

theorem code_6 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[6]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 2], srcs := [PTX.Opnd.reg 48, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 6) (by kernel_rfl)

theorem code_7 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[7]? = some
    { guard := some (2, false), op := PTX.Op.bra 20 false } :=
  codeSlice_at shardCode_ok (i := 7) (by kernel_rfl)

theorem code_8 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[8]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 57],
          srcs := [PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 8) (by kernel_rfl)

theorem code_9 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[9]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 56],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 9) (by kernel_rfl)

theorem code_10 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[10]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [none, some 976], srcs := [],
          mask := some (PTX.Opnd.reg 57) } } :=
  codeSlice_at shardCode_ok (i := 10) (by kernel_rfl)

theorem code_11 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[11]? = some
    { guard := some (976, false),
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.s) 32, dsts := [some 56],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 11) (by kernel_rfl)

theorem code_12 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[12]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 3], srcs := [PTX.Opnd.reg 56, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 12) (by kernel_rfl)

theorem code_13 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[13]? = some
    { guard := some (3, false), op := PTX.Op.bra 20 false } :=
  codeSlice_at shardCode_ok (i := 13) (by kernel_rfl)

theorem code_14 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[14]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 899 (PTX.Opnd.reg 896)) } :=
  codeSlice_at shardCode_ok (i := 14) (by kernel_rfl)

theorem code_15 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[15]? = some
    { guard := none, op := PTX.Op.prefetchTensorMap true 64 (PTX.Opnd.reg 899) } :=
  codeSlice_at shardCode_ok (i := 15) (by kernel_rfl)

theorem code_16 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[16]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 900 (PTX.Opnd.reg 895)) } :=
  codeSlice_at shardCode_ok (i := 16) (by kernel_rfl)

theorem code_17 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[17]? = some
    { guard := none, op := PTX.Op.prefetchTensorMap true 64 (PTX.Opnd.reg 900) } :=
  codeSlice_at shardCode_ok (i := 17) (by kernel_rfl)

theorem code_18 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[18]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 901 (PTX.Opnd.reg 894)) } :=
  codeSlice_at shardCode_ok (i := 18) (by kernel_rfl)

theorem code_19 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[19]? = some
    { guard := none, op := PTX.Op.prefetchTensorMap true 64 (PTX.Opnd.reg 901) } :=
  codeSlice_at shardCode_ok (i := 19) (by kernel_rfl)

theorem code_20 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[20]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 58],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.tid, dim := some (PTX.Dim.y) }] } } :=
  codeSlice_at shardCode_ok (i := 20) (by kernel_rfl)

theorem code_21 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[21]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 59],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.tid, dim := some (PTX.Dim.z) }] } } :=
  codeSlice_at shardCode_ok (i := 21) (by kernel_rfl)

theorem code_22 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[22]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 60],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.ntid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 22) (by kernel_rfl)

theorem code_23 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[23]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 61],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.ntid, dim := some (PTX.Dim.y) }] } } :=
  codeSlice_at shardCode_ok (i := 23) (by kernel_rfl)

theorem code_24 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[24]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 62], srcs := [PTX.Opnd.reg 59, PTX.Opnd.reg 61, PTX.Opnd.reg 58] } } :=
  codeSlice_at shardCode_ok (i := 24) (by kernel_rfl)

theorem code_25 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[25]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 63], srcs := [PTX.Opnd.reg 62, PTX.Opnd.reg 60] } } :=
  codeSlice_at shardCode_ok (i := 25) (by kernel_rfl)

theorem code_26 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[26]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false, dsts := [some 64],
          srcs := [PTX.Opnd.reg 63, PTX.Opnd.reg 47] } } :=
  codeSlice_at shardCode_ok (i := 26) (by kernel_rfl)

theorem code_27 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[27]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 4], srcs := [PTX.Opnd.reg 64, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 27) (by kernel_rfl)

theorem code_28 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[28]? = some
    { guard := some (4, false), op := PTX.Op.bra 70 false } :=
  codeSlice_at shardCode_ok (i := 28) (by kernel_rfl)

theorem code_29 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[29]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 87],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 29) (by kernel_rfl)

theorem code_30 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[30]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 65], srcs := [PTX.Opnd.reg 87, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 30) (by kernel_rfl)

theorem code_31 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[31]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 66],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 31) (by kernel_rfl)

theorem code_32 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[32]? = some
    { guard := none, op := PTX.Op.mbarInit 65 0 (PTX.Opnd.reg 66) } :=
  codeSlice_at shardCode_ok (i := 32) (by kernel_rfl)

theorem code_33 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[33]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 67], srcs := [PTX.Opnd.reg 87, PTX.Opnd.imm 16] } } :=
  codeSlice_at shardCode_ok (i := 33) (by kernel_rfl)

theorem code_34 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[34]? = some
    { guard := none, op := PTX.Op.mbarInit 67 0 (PTX.Opnd.reg 66) } :=
  codeSlice_at shardCode_ok (i := 34) (by kernel_rfl)

theorem code_35 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[35]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 68], srcs := [PTX.Opnd.reg 87, PTX.Opnd.imm 24] } } :=
  codeSlice_at shardCode_ok (i := 35) (by kernel_rfl)

theorem code_36 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[36]? = some
    { guard := none, op := PTX.Op.mbarInit 68 0 (PTX.Opnd.reg 66) } :=
  codeSlice_at shardCode_ok (i := 36) (by kernel_rfl)

theorem code_37 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[37]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 69], srcs := [PTX.Opnd.reg 87, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 37) (by kernel_rfl)

theorem code_38 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[38]? = some
    { guard := none, op := PTX.Op.mbarInit 69 0 (PTX.Opnd.reg 66) } :=
  codeSlice_at shardCode_ok (i := 38) (by kernel_rfl)

theorem code_39 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[39]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 70], srcs := [PTX.Opnd.reg 87, PTX.Opnd.imm 40] } } :=
  codeSlice_at shardCode_ok (i := 39) (by kernel_rfl)

theorem code_40 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[40]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 71],
          srcs := [PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 40) (by kernel_rfl)

theorem code_41 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[41]? = some
    { guard := none, op := PTX.Op.mbarInit 70 0 (PTX.Opnd.reg 71) } :=
  codeSlice_at shardCode_ok (i := 41) (by kernel_rfl)

theorem code_42 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[42]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 72], srcs := [PTX.Opnd.reg 87, PTX.Opnd.imm 48] } } :=
  codeSlice_at shardCode_ok (i := 42) (by kernel_rfl)

theorem code_43 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[43]? = some
    { guard := none, op := PTX.Op.mbarInit 72 0 (PTX.Opnd.reg 71) } :=
  codeSlice_at shardCode_ok (i := 43) (by kernel_rfl)

theorem code_44 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[44]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 73], srcs := [PTX.Opnd.reg 87, PTX.Opnd.imm 56] } } :=
  codeSlice_at shardCode_ok (i := 44) (by kernel_rfl)

theorem code_45 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[45]? = some
    { guard := none, op := PTX.Op.mbarInit 73 0 (PTX.Opnd.reg 71) } :=
  codeSlice_at shardCode_ok (i := 45) (by kernel_rfl)

theorem code_46 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[46]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 74], srcs := [PTX.Opnd.reg 87, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 46) (by kernel_rfl)

theorem code_47 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[47]? = some
    { guard := none, op := PTX.Op.mbarInit 74 0 (PTX.Opnd.reg 71) } :=
  codeSlice_at shardCode_ok (i := 47) (by kernel_rfl)

theorem code_48 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[48]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 75], srcs := [PTX.Opnd.reg 87, PTX.Opnd.imm 72] } } :=
  codeSlice_at shardCode_ok (i := 48) (by kernel_rfl)

theorem code_49 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[49]? = some
    { guard := none, op := PTX.Op.mbarInit 75 0 (PTX.Opnd.reg 66) } :=
  codeSlice_at shardCode_ok (i := 49) (by kernel_rfl)

theorem code_50 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[50]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 76], srcs := [PTX.Opnd.reg 87, PTX.Opnd.imm 80] } } :=
  codeSlice_at shardCode_ok (i := 50) (by kernel_rfl)

theorem code_51 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[51]? = some
    { guard := none, op := PTX.Op.mbarInit 76 0 (PTX.Opnd.reg 66) } :=
  codeSlice_at shardCode_ok (i := 51) (by kernel_rfl)

theorem code_52 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[52]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 77], srcs := [PTX.Opnd.reg 87, PTX.Opnd.imm 88] } } :=
  codeSlice_at shardCode_ok (i := 52) (by kernel_rfl)

theorem code_53 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[53]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 78],
          srcs := [PTX.Opnd.imm 256] } } :=
  codeSlice_at shardCode_ok (i := 53) (by kernel_rfl)

theorem code_54 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[54]? = some
    { guard := none, op := PTX.Op.mbarInit 77 0 (PTX.Opnd.reg 78) } :=
  codeSlice_at shardCode_ok (i := 54) (by kernel_rfl)

theorem code_55 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[55]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 79], srcs := [PTX.Opnd.reg 87, PTX.Opnd.imm 96] } } :=
  codeSlice_at shardCode_ok (i := 55) (by kernel_rfl)

theorem code_56 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[56]? = some
    { guard := none, op := PTX.Op.mbarInit 79 0 (PTX.Opnd.reg 78) } :=
  codeSlice_at shardCode_ok (i := 56) (by kernel_rfl)

theorem code_57 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[57]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 80], srcs := [PTX.Opnd.reg 87, PTX.Opnd.imm 104] } } :=
  codeSlice_at shardCode_ok (i := 57) (by kernel_rfl)

theorem code_58 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[58]? = some
    { guard := none, op := PTX.Op.mbarInit 80 0 (PTX.Opnd.reg 66) } :=
  codeSlice_at shardCode_ok (i := 58) (by kernel_rfl)

theorem code_59 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[59]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 81], srcs := [PTX.Opnd.reg 87, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 59) (by kernel_rfl)

theorem code_60 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[60]? = some
    { guard := none, op := PTX.Op.mbarInit 81 0 (PTX.Opnd.reg 66) } :=
  codeSlice_at shardCode_ok (i := 60) (by kernel_rfl)

theorem code_61 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[61]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 82], srcs := [PTX.Opnd.reg 87, PTX.Opnd.imm 120] } } :=
  codeSlice_at shardCode_ok (i := 61) (by kernel_rfl)

theorem code_62 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[62]? = some
    { guard := none, op := PTX.Op.mbarInit 82 0 (PTX.Opnd.reg 66) } :=
  codeSlice_at shardCode_ok (i := 62) (by kernel_rfl)

theorem code_63 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[63]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 83], srcs := [PTX.Opnd.reg 87, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 63) (by kernel_rfl)

theorem code_64 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[64]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 84],
          srcs := [PTX.Opnd.imm 10] } } :=
  codeSlice_at shardCode_ok (i := 64) (by kernel_rfl)

theorem code_65 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[65]? = some
    { guard := none, op := PTX.Op.mbarInit 83 0 (PTX.Opnd.reg 84) } :=
  codeSlice_at shardCode_ok (i := 65) (by kernel_rfl)

theorem code_66 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[66]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 85], srcs := [PTX.Opnd.reg 87, PTX.Opnd.imm 160] } } :=
  codeSlice_at shardCode_ok (i := 66) (by kernel_rfl)

theorem code_67 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[67]? = some
    { guard := none, op := PTX.Op.mbarInit 85 0 (PTX.Opnd.reg 66) } :=
  codeSlice_at shardCode_ok (i := 67) (by kernel_rfl)

theorem code_68 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[68]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 86], srcs := [PTX.Opnd.reg 87, PTX.Opnd.imm 168] } } :=
  codeSlice_at shardCode_ok (i := 68) (by kernel_rfl)

theorem code_69 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[69]? = some
    { guard := none, op := PTX.Op.mbarInit 86 0 (PTX.Opnd.reg 66) } :=
  codeSlice_at shardCode_ok (i := 69) (by kernel_rfl)

theorem code_70 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[70]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 5], srcs := [PTX.Opnd.reg 48, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 70) (by kernel_rfl)

theorem code_71 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[71]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 89],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 71) (by kernel_rfl)

theorem code_72 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[72]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 64, src := PTX.DType.int (PTX.IType.u) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 903, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 89] } } :=
  codeSlice_at shardCode_ok (i := 72) (by kernel_rfl)

theorem code_73 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[73]? = some
    { guard := none,
      op := PTX.Op.addr (PTX.AddrInstr.cvta false (PTX.StateSpace.shared (PTX.SharedWindow.cta)) 64
          904 (PTX.Opnd.reg 903)) } :=
  codeSlice_at shardCode_ok (i := 73) (by kernel_rfl)

theorem code_74 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[74]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 902], srcs := [PTX.Opnd.reg 904, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 74) (by kernel_rfl)

theorem code_75 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[75]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 88],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 75) (by kernel_rfl)

theorem code_76 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[76]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.mapa true 64 926 (PTX.Opnd.reg 902) (PTX.Opnd.reg 88)) } :=
  codeSlice_at shardCode_ok (i := 76) (by kernel_rfl)

theorem code_77 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[77]? = some
    { guard := some (5, false), op := PTX.Op.bra 82 false } :=
  codeSlice_at shardCode_ok (i := 77) (by kernel_rfl)

theorem code_78 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[78]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 90],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 78) (by kernel_rfl)

theorem code_79 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[79]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 91],
          srcs := [PTX.Opnd.imm 512] } } :=
  codeSlice_at shardCode_ok (i := 79) (by kernel_rfl)

theorem code_80 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[80]? = some
    { guard := none, op := PTX.Op.tcAlloc (PTX.CtaGroup.two) 90 0 (PTX.Opnd.reg 91) } :=
  codeSlice_at shardCode_ok (i := 80) (by kernel_rfl)

theorem code_81 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[81]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.barWarp, ty := none, dsts := [], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 81) (by kernel_rfl)

theorem code_82 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[82]? = some
    { guard := none,
      op := PTX.Op.fence (PTX.FenceInstr.proxy
          (PTX.ProxyFence.async (some (PTX.StateSpace.shared (PTX.SharedWindow.cta)))) none
          none) } :=
  codeSlice_at shardCode_ok (i := 82) (by kernel_rfl)

theorem code_83 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[83]? = some
    { guard := none, op := PTX.Op.fenceMbarInit } :=
  codeSlice_at shardCode_ok (i := 83) (by kernel_rfl)

theorem code_84 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[84]? = some
    { guard := none, op := PTX.Op.cluster (PTX.ClusterOp.arrive true true) } :=
  codeSlice_at shardCode_ok (i := 84) (by kernel_rfl)

theorem code_85 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[85]? = some
    { guard := none, op := PTX.Op.cluster (PTX.ClusterOp.wait true) } :=
  codeSlice_at shardCode_ok (i := 85) (by kernel_rfl)

theorem code_86 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[86]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 92], srcs := [PTX.Opnd.reg 48, PTX.Opnd.imm (-4)] } } :=
  codeSlice_at shardCode_ok (i := 86) (by kernel_rfl)

theorem code_87 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[87]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 6], srcs := [PTX.Opnd.reg 92, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 87) (by kernel_rfl)

theorem code_88 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[88]? = some
    { guard := some (6, false), op := PTX.Op.bra 617 false } :=
  codeSlice_at shardCode_ok (i := 88) (by kernel_rfl)

theorem code_89 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[89]? = some
    { guard := none, op := PTX.Op.setMaxReg false 56 } :=
  codeSlice_at shardCode_ok (i := 89) (by kernel_rfl)

theorem code_90 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[90]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 20], srcs := [PTX.Opnd.reg 48, PTX.Opnd.imm 10] } } :=
  codeSlice_at shardCode_ok (i := 90) (by kernel_rfl)

theorem code_91 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[91]? = some
    { guard := some (20, false), op := PTX.Op.bra 405 false } :=
  codeSlice_at shardCode_ok (i := 91) (by kernel_rfl)

theorem code_92 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[92]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 21], srcs := [PTX.Opnd.reg 48, PTX.Opnd.imm 11] } } :=
  codeSlice_at shardCode_ok (i := 92) (by kernel_rfl)

theorem code_93 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[93]? = some
    { guard := some (21, false), op := PTX.Op.bra 454 false } :=
  codeSlice_at shardCode_ok (i := 93) (by kernel_rfl)

theorem code_94 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[94]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 649],
          srcs := [PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 94) (by kernel_rfl)

theorem code_95 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[95]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 648],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 95) (by kernel_rfl)

theorem code_96 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[96]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [none, some 977], srcs := [],
          mask := some (PTX.Opnd.reg 649) } } :=
  codeSlice_at shardCode_ok (i := 96) (by kernel_rfl)

theorem code_97 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[97]? = some
    { guard := some (977, false),
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.s) 32, dsts := [some 648],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 97) (by kernel_rfl)

theorem code_98 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[98]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 25], srcs := [PTX.Opnd.reg 648, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 98) (by kernel_rfl)

theorem code_99 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[99]? = some
    { guard := some (25, false), op := PTX.Op.bra 1087 false } :=
  codeSlice_at shardCode_ok (i := 99) (by kernel_rfl)

theorem code_100 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[100]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 650],
          srcs :=
            [PTX.Opnd.sreg { name := PTX.SRegName.ctaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 100) (by kernel_rfl)

theorem code_101 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[101]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 651], srcs := [PTX.Opnd.reg 650, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 101) (by kernel_rfl)

theorem code_102 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[102]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 878], srcs := [PTX.Opnd.reg 651, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 102) (by kernel_rfl)

theorem code_103 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[103]? = some
    { guard := none,
      op := PTX.Op.addr (PTX.AddrInstr.cvta true (PTX.StateSpace.shared (PTX.SharedWindow.cluster))
          64 925 (PTX.Opnd.reg 926)) } :=
  codeSlice_at shardCode_ok (i := 103) (by kernel_rfl)

theorem code_104 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[104]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 32, src := PTX.DType.int (PTX.IType.u) 64, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 750, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 925] } } :=
  codeSlice_at shardCode_ok (i := 104) (by kernel_rfl)

theorem code_105 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[105]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 652], srcs := [PTX.Opnd.reg 650, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 105) (by kernel_rfl)

theorem code_106 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[106]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 653], srcs := [PTX.Opnd.reg 652, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 106) (by kernel_rfl)

theorem code_107 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[107]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 654], srcs := [PTX.Opnd.reg 650, PTX.Opnd.imm 6] } } :=
  codeSlice_at shardCode_ok (i := 107) (by kernel_rfl)

theorem code_108 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[108]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 655], srcs := [PTX.Opnd.reg 654, PTX.Opnd.imm 33554424] } } :=
  codeSlice_at shardCode_ok (i := 108) (by kernel_rfl)

theorem code_109 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[109]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 879], srcs := [PTX.Opnd.reg 655, PTX.Opnd.reg 653] } } :=
  codeSlice_at shardCode_ok (i := 109) (by kernel_rfl)

theorem code_110 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[110]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 876],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 110) (by kernel_rfl)

theorem code_111 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[111]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 49], srcs := [PTX.Opnd.reg 879, PTX.Opnd.imm 9] } } :=
  codeSlice_at shardCode_ok (i := 111) (by kernel_rfl)

theorem code_112 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[112]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false, dsts := [some 50],
          srcs := [PTX.Opnd.reg 49, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 112) (by kernel_rfl)

theorem code_113 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[113]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 51], srcs := [PTX.Opnd.reg 878, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 113) (by kernel_rfl)

theorem code_114 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[114]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 877],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 114) (by kernel_rfl)

theorem code_115 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[115]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 670],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 115) (by kernel_rfl)

theorem code_116 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[116]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 656], srcs := [PTX.Opnd.reg 670, PTX.Opnd.imm 40] } } :=
  codeSlice_at shardCode_ok (i := 116) (by kernel_rfl)

theorem code_117 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[117]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 657],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 117) (by kernel_rfl)

theorem code_118 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[118]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 658],
          srcs := [PTX.Opnd.imm 10000000] } } :=
  codeSlice_at shardCode_ok (i := 118) (by kernel_rfl)

theorem code_119 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[119]? = some
    { guard := none,
      op := PTX.Op.mbarWait 978 656 0 (PTX.Opnd.reg 657) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 119) (by kernel_rfl)

theorem code_120 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[120]? = some
    { guard := some (978, false), op := PTX.Op.bra 122 true } :=
  codeSlice_at shardCode_ok (i := 120) (by kernel_rfl)

theorem code_121 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[121]? = some
    { guard := none, op := PTX.Op.bra 119 true } :=
  codeSlice_at shardCode_ok (i := 121) (by kernel_rfl)

theorem code_122 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[122]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 661], srcs := [PTX.Opnd.reg 877, PTX.Opnd.imm 6] } } :=
  codeSlice_at shardCode_ok (i := 122) (by kernel_rfl)

theorem code_123 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[123]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 659],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 123) (by kernel_rfl)

theorem code_124 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[124]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 671], srcs := [PTX.Opnd.reg 659, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 124) (by kernel_rfl)

theorem code_125 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[125]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 662], srcs := [PTX.Opnd.reg 49, PTX.Opnd.reg 671] } } :=
  codeSlice_at shardCode_ok (i := 125) (by kernel_rfl)

theorem code_126 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[126]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 927 (PTX.Opnd.reg 896)) } :=
  codeSlice_at shardCode_ok (i := 126) (by kernel_rfl)

theorem code_127 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[127]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 660], srcs := [PTX.Opnd.reg 670, PTX.Opnd.imm 1024] } } :=
  codeSlice_at shardCode_ok (i := 127) (by kernel_rfl)

theorem code_128 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[128]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 660 0 (PTX.Opnd.reg 927) [PTX.Opnd.reg 661, PTX.Opnd.reg 662]
        750 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 128) (by kernel_rfl)

theorem code_129 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[129]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 663],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 129) (by kernel_rfl)

theorem code_130 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[130]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 672], srcs := [PTX.Opnd.reg 663, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 130) (by kernel_rfl)

theorem code_131 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[131]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 665], srcs := [PTX.Opnd.reg 50, PTX.Opnd.reg 672] } } :=
  codeSlice_at shardCode_ok (i := 131) (by kernel_rfl)

theorem code_132 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[132]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 664], srcs := [PTX.Opnd.reg 670, PTX.Opnd.imm 17408] } } :=
  codeSlice_at shardCode_ok (i := 132) (by kernel_rfl)

theorem code_133 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[133]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 664 0 (PTX.Opnd.reg 927) [PTX.Opnd.reg 661, PTX.Opnd.reg 665]
        750 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 133) (by kernel_rfl)

theorem code_134 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[134]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 666],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 134) (by kernel_rfl)

theorem code_135 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[135]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 673], srcs := [PTX.Opnd.reg 666, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 135) (by kernel_rfl)

theorem code_136 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[136]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 668], srcs := [PTX.Opnd.reg 51, PTX.Opnd.reg 673] } } :=
  codeSlice_at shardCode_ok (i := 136) (by kernel_rfl)

theorem code_137 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[137]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 928 (PTX.Opnd.reg 895)) } :=
  codeSlice_at shardCode_ok (i := 137) (by kernel_rfl)

theorem code_138 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[138]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 667], srcs := [PTX.Opnd.reg 670, PTX.Opnd.imm 132096] } } :=
  codeSlice_at shardCode_ok (i := 138) (by kernel_rfl)

theorem code_139 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[139]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 667 0 (PTX.Opnd.reg 928) [PTX.Opnd.reg 661, PTX.Opnd.reg 668]
        750 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 139) (by kernel_rfl)

theorem code_140 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[140]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 669],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 140) (by kernel_rfl)

theorem code_141 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[141]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 26], srcs := [PTX.Opnd.reg 669, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 141) (by kernel_rfl)

theorem code_142 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[142]? = some
    { guard := some (26, false), op := PTX.Op.bra 145 false } :=
  codeSlice_at shardCode_ok (i := 142) (by kernel_rfl)

theorem code_143 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[143]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 674],
          srcs := [PTX.Opnd.imm 98304] } } :=
  codeSlice_at shardCode_ok (i := 143) (by kernel_rfl)

theorem code_144 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[144]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 750 0 (PTX.Opnd.reg 674) (PTX.Opnd.imm 1) true true
        (PTX.MbarScope.cta) none } :=
  codeSlice_at shardCode_ok (i := 144) (by kernel_rfl)

theorem code_145 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[145]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 689],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 145) (by kernel_rfl)

theorem code_146 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[146]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 675], srcs := [PTX.Opnd.reg 689, PTX.Opnd.imm 48] } } :=
  codeSlice_at shardCode_ok (i := 146) (by kernel_rfl)

theorem code_147 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[147]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 676],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 147) (by kernel_rfl)

theorem code_148 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[148]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 677],
          srcs := [PTX.Opnd.imm 10000000] } } :=
  codeSlice_at shardCode_ok (i := 148) (by kernel_rfl)

theorem code_149 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[149]? = some
    { guard := none,
      op := PTX.Op.mbarWait 979 675 0 (PTX.Opnd.reg 676) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 149) (by kernel_rfl)

theorem code_150 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[150]? = some
    { guard := some (979, false), op := PTX.Op.bra 152 true } :=
  codeSlice_at shardCode_ok (i := 150) (by kernel_rfl)

theorem code_151 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[151]? = some
    { guard := none, op := PTX.Op.bra 149 true } :=
  codeSlice_at shardCode_ok (i := 151) (by kernel_rfl)

theorem code_152 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[152]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 680], srcs := [PTX.Opnd.reg 661, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 152) (by kernel_rfl)

theorem code_153 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[153]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 678],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 153) (by kernel_rfl)

theorem code_154 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[154]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 690], srcs := [PTX.Opnd.reg 678, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 154) (by kernel_rfl)

theorem code_155 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[155]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 681], srcs := [PTX.Opnd.reg 49, PTX.Opnd.reg 690] } } :=
  codeSlice_at shardCode_ok (i := 155) (by kernel_rfl)

theorem code_156 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[156]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 770], srcs := [PTX.Opnd.reg 750, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 156) (by kernel_rfl)

theorem code_157 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[157]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 679], srcs := [PTX.Opnd.reg 689, PTX.Opnd.imm 33792] } } :=
  codeSlice_at shardCode_ok (i := 157) (by kernel_rfl)

theorem code_158 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[158]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 679 0 (PTX.Opnd.reg 927) [PTX.Opnd.reg 680, PTX.Opnd.reg 681]
        770 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 158) (by kernel_rfl)

theorem code_159 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[159]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 682],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 159) (by kernel_rfl)

theorem code_160 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[160]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 691], srcs := [PTX.Opnd.reg 682, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 160) (by kernel_rfl)

theorem code_161 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[161]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 684], srcs := [PTX.Opnd.reg 50, PTX.Opnd.reg 691] } } :=
  codeSlice_at shardCode_ok (i := 161) (by kernel_rfl)

theorem code_162 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[162]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 683], srcs := [PTX.Opnd.reg 689, PTX.Opnd.imm 50176] } } :=
  codeSlice_at shardCode_ok (i := 162) (by kernel_rfl)

theorem code_163 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[163]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 683 0 (PTX.Opnd.reg 927) [PTX.Opnd.reg 680, PTX.Opnd.reg 684]
        770 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 163) (by kernel_rfl)

theorem code_164 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[164]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 685],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 164) (by kernel_rfl)

theorem code_165 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[165]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 692], srcs := [PTX.Opnd.reg 685, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 165) (by kernel_rfl)

theorem code_166 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[166]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 687], srcs := [PTX.Opnd.reg 51, PTX.Opnd.reg 692] } } :=
  codeSlice_at shardCode_ok (i := 166) (by kernel_rfl)

theorem code_167 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[167]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 686], srcs := [PTX.Opnd.reg 689, PTX.Opnd.imm 148480] } } :=
  codeSlice_at shardCode_ok (i := 167) (by kernel_rfl)

theorem code_168 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[168]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 686 0 (PTX.Opnd.reg 928) [PTX.Opnd.reg 680, PTX.Opnd.reg 687]
        770 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 168) (by kernel_rfl)

theorem code_169 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[169]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 688],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 169) (by kernel_rfl)

theorem code_170 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[170]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 27], srcs := [PTX.Opnd.reg 688, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 170) (by kernel_rfl)

theorem code_171 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[171]? = some
    { guard := some (27, false), op := PTX.Op.bra 174 false } :=
  codeSlice_at shardCode_ok (i := 171) (by kernel_rfl)

theorem code_172 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[172]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 693],
          srcs := [PTX.Opnd.imm 98304] } } :=
  codeSlice_at shardCode_ok (i := 172) (by kernel_rfl)

theorem code_173 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[173]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 770 0 (PTX.Opnd.reg 693) (PTX.Opnd.imm 1) true true
        (PTX.MbarScope.cta) none } :=
  codeSlice_at shardCode_ok (i := 173) (by kernel_rfl)

theorem code_174 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[174]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 708],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 174) (by kernel_rfl)

theorem code_175 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[175]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 694], srcs := [PTX.Opnd.reg 708, PTX.Opnd.imm 56] } } :=
  codeSlice_at shardCode_ok (i := 175) (by kernel_rfl)

theorem code_176 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[176]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 695],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 176) (by kernel_rfl)

theorem code_177 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[177]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 696],
          srcs := [PTX.Opnd.imm 10000000] } } :=
  codeSlice_at shardCode_ok (i := 177) (by kernel_rfl)

theorem code_178 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[178]? = some
    { guard := none,
      op := PTX.Op.mbarWait 980 694 0 (PTX.Opnd.reg 695) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 178) (by kernel_rfl)

theorem code_179 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[179]? = some
    { guard := some (980, false), op := PTX.Op.bra 181 true } :=
  codeSlice_at shardCode_ok (i := 179) (by kernel_rfl)

theorem code_180 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[180]? = some
    { guard := none, op := PTX.Op.bra 178 true } :=
  codeSlice_at shardCode_ok (i := 180) (by kernel_rfl)

theorem code_181 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[181]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 699], srcs := [PTX.Opnd.reg 680, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 181) (by kernel_rfl)

theorem code_182 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[182]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 697],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 182) (by kernel_rfl)

theorem code_183 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[183]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 709], srcs := [PTX.Opnd.reg 697, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 183) (by kernel_rfl)

theorem code_184 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[184]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 700], srcs := [PTX.Opnd.reg 49, PTX.Opnd.reg 709] } } :=
  codeSlice_at shardCode_ok (i := 184) (by kernel_rfl)

theorem code_185 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[185]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 790], srcs := [PTX.Opnd.reg 750, PTX.Opnd.imm 16] } } :=
  codeSlice_at shardCode_ok (i := 185) (by kernel_rfl)

theorem code_186 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[186]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 698], srcs := [PTX.Opnd.reg 708, PTX.Opnd.imm 66560] } } :=
  codeSlice_at shardCode_ok (i := 186) (by kernel_rfl)

theorem code_187 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[187]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 698 0 (PTX.Opnd.reg 927) [PTX.Opnd.reg 699, PTX.Opnd.reg 700]
        790 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 187) (by kernel_rfl)

theorem code_188 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[188]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 701],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 188) (by kernel_rfl)

theorem code_189 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[189]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 710], srcs := [PTX.Opnd.reg 701, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 189) (by kernel_rfl)

theorem code_190 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[190]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 703], srcs := [PTX.Opnd.reg 50, PTX.Opnd.reg 710] } } :=
  codeSlice_at shardCode_ok (i := 190) (by kernel_rfl)

theorem code_191 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[191]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 702], srcs := [PTX.Opnd.reg 708, PTX.Opnd.imm 82944] } } :=
  codeSlice_at shardCode_ok (i := 191) (by kernel_rfl)

theorem code_192 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[192]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 702 0 (PTX.Opnd.reg 927) [PTX.Opnd.reg 699, PTX.Opnd.reg 703]
        790 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 192) (by kernel_rfl)

theorem code_193 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[193]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 704],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 193) (by kernel_rfl)

theorem code_194 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[194]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 711], srcs := [PTX.Opnd.reg 704, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 194) (by kernel_rfl)

theorem code_195 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[195]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 706], srcs := [PTX.Opnd.reg 51, PTX.Opnd.reg 711] } } :=
  codeSlice_at shardCode_ok (i := 195) (by kernel_rfl)

theorem code_196 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[196]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 705], srcs := [PTX.Opnd.reg 708, PTX.Opnd.imm 164864] } } :=
  codeSlice_at shardCode_ok (i := 196) (by kernel_rfl)

theorem code_197 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[197]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 705 0 (PTX.Opnd.reg 928) [PTX.Opnd.reg 699, PTX.Opnd.reg 706]
        790 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 197) (by kernel_rfl)

theorem code_198 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[198]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 707],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 198) (by kernel_rfl)

theorem code_199 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[199]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 28], srcs := [PTX.Opnd.reg 707, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 199) (by kernel_rfl)

theorem code_200 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[200]? = some
    { guard := some (28, false), op := PTX.Op.bra 203 false } :=
  codeSlice_at shardCode_ok (i := 200) (by kernel_rfl)

theorem code_201 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[201]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 712],
          srcs := [PTX.Opnd.imm 98304] } } :=
  codeSlice_at shardCode_ok (i := 201) (by kernel_rfl)

theorem code_202 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[202]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 790 0 (PTX.Opnd.reg 712) (PTX.Opnd.imm 1) true true
        (PTX.MbarScope.cta) none } :=
  codeSlice_at shardCode_ok (i := 202) (by kernel_rfl)

theorem code_203 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[203]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 727],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 203) (by kernel_rfl)

theorem code_204 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[204]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 713], srcs := [PTX.Opnd.reg 727, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 204) (by kernel_rfl)

theorem code_205 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[205]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 714],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 205) (by kernel_rfl)

theorem code_206 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[206]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 715],
          srcs := [PTX.Opnd.imm 10000000] } } :=
  codeSlice_at shardCode_ok (i := 206) (by kernel_rfl)

theorem code_207 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[207]? = some
    { guard := none,
      op := PTX.Op.mbarWait 981 713 0 (PTX.Opnd.reg 714) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 207) (by kernel_rfl)

theorem code_208 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[208]? = some
    { guard := some (981, false), op := PTX.Op.bra 210 true } :=
  codeSlice_at shardCode_ok (i := 208) (by kernel_rfl)

theorem code_209 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[209]? = some
    { guard := none, op := PTX.Op.bra 207 true } :=
  codeSlice_at shardCode_ok (i := 209) (by kernel_rfl)

theorem code_210 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[210]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 718], srcs := [PTX.Opnd.reg 680, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 210) (by kernel_rfl)

theorem code_211 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[211]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 716],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 211) (by kernel_rfl)

theorem code_212 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[212]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 728], srcs := [PTX.Opnd.reg 716, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 212) (by kernel_rfl)

theorem code_213 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[213]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 719], srcs := [PTX.Opnd.reg 49, PTX.Opnd.reg 728] } } :=
  codeSlice_at shardCode_ok (i := 213) (by kernel_rfl)

theorem code_214 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[214]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 810], srcs := [PTX.Opnd.reg 750, PTX.Opnd.imm 24] } } :=
  codeSlice_at shardCode_ok (i := 214) (by kernel_rfl)

theorem code_215 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[215]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 717], srcs := [PTX.Opnd.reg 727, PTX.Opnd.imm 99328] } } :=
  codeSlice_at shardCode_ok (i := 215) (by kernel_rfl)

theorem code_216 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[216]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 717 0 (PTX.Opnd.reg 927) [PTX.Opnd.reg 718, PTX.Opnd.reg 719]
        810 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 216) (by kernel_rfl)

theorem code_217 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[217]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 720],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 217) (by kernel_rfl)

theorem code_218 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[218]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 729], srcs := [PTX.Opnd.reg 720, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 218) (by kernel_rfl)

theorem code_219 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[219]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 722], srcs := [PTX.Opnd.reg 50, PTX.Opnd.reg 729] } } :=
  codeSlice_at shardCode_ok (i := 219) (by kernel_rfl)

theorem code_220 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[220]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 721], srcs := [PTX.Opnd.reg 727, PTX.Opnd.imm 115712] } } :=
  codeSlice_at shardCode_ok (i := 220) (by kernel_rfl)

theorem code_221 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[221]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 721 0 (PTX.Opnd.reg 927) [PTX.Opnd.reg 718, PTX.Opnd.reg 722]
        810 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 221) (by kernel_rfl)

theorem code_222 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[222]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 723],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 222) (by kernel_rfl)

theorem code_223 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[223]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 730], srcs := [PTX.Opnd.reg 723, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 223) (by kernel_rfl)

theorem code_224 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[224]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 725], srcs := [PTX.Opnd.reg 51, PTX.Opnd.reg 730] } } :=
  codeSlice_at shardCode_ok (i := 224) (by kernel_rfl)

theorem code_225 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[225]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 724], srcs := [PTX.Opnd.reg 727, PTX.Opnd.imm 181248] } } :=
  codeSlice_at shardCode_ok (i := 225) (by kernel_rfl)

theorem code_226 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[226]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 724 0 (PTX.Opnd.reg 928) [PTX.Opnd.reg 718, PTX.Opnd.reg 725]
        810 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 226) (by kernel_rfl)

theorem code_227 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[227]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 726],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 227) (by kernel_rfl)

theorem code_228 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[228]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 29], srcs := [PTX.Opnd.reg 726, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 228) (by kernel_rfl)

theorem code_229 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[229]? = some
    { guard := some (29, false), op := PTX.Op.bra 232 false } :=
  codeSlice_at shardCode_ok (i := 229) (by kernel_rfl)

theorem code_230 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[230]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 731],
          srcs := [PTX.Opnd.imm 98304] } } :=
  codeSlice_at shardCode_ok (i := 230) (by kernel_rfl)

theorem code_231 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[231]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 810 0 (PTX.Opnd.reg 731) (PTX.Opnd.imm 1) true true
        (PTX.MbarScope.cta) none } :=
  codeSlice_at shardCode_ok (i := 231) (by kernel_rfl)

theorem code_232 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[232]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 746],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 232) (by kernel_rfl)

theorem code_233 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[233]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 732], srcs := [PTX.Opnd.reg 746, PTX.Opnd.imm 40] } } :=
  codeSlice_at shardCode_ok (i := 233) (by kernel_rfl)

theorem code_234 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[234]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 733],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 234) (by kernel_rfl)

theorem code_235 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[235]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 734],
          srcs := [PTX.Opnd.imm 10000000] } } :=
  codeSlice_at shardCode_ok (i := 235) (by kernel_rfl)

theorem code_236 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[236]? = some
    { guard := none,
      op := PTX.Op.mbarWait 982 732 0 (PTX.Opnd.reg 733) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 236) (by kernel_rfl)

theorem code_237 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[237]? = some
    { guard := some (982, false), op := PTX.Op.bra 239 true } :=
  codeSlice_at shardCode_ok (i := 237) (by kernel_rfl)

theorem code_238 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[238]? = some
    { guard := none, op := PTX.Op.bra 236 true } :=
  codeSlice_at shardCode_ok (i := 238) (by kernel_rfl)

theorem code_239 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[239]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 737], srcs := [PTX.Opnd.reg 680, PTX.Opnd.imm 192] } } :=
  codeSlice_at shardCode_ok (i := 239) (by kernel_rfl)

theorem code_240 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[240]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 735],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 240) (by kernel_rfl)

theorem code_241 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[241]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 747], srcs := [PTX.Opnd.reg 735, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 241) (by kernel_rfl)

theorem code_242 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[242]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 738], srcs := [PTX.Opnd.reg 49, PTX.Opnd.reg 747] } } :=
  codeSlice_at shardCode_ok (i := 242) (by kernel_rfl)

theorem code_243 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[243]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 736], srcs := [PTX.Opnd.reg 746, PTX.Opnd.imm 1024] } } :=
  codeSlice_at shardCode_ok (i := 243) (by kernel_rfl)

theorem code_244 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[244]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 736 0 (PTX.Opnd.reg 927) [PTX.Opnd.reg 737, PTX.Opnd.reg 738]
        750 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 244) (by kernel_rfl)

theorem code_245 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[245]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 739],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 245) (by kernel_rfl)

theorem code_246 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[246]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 748], srcs := [PTX.Opnd.reg 739, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 246) (by kernel_rfl)

theorem code_247 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[247]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 741], srcs := [PTX.Opnd.reg 50, PTX.Opnd.reg 748] } } :=
  codeSlice_at shardCode_ok (i := 247) (by kernel_rfl)

theorem code_248 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[248]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 740], srcs := [PTX.Opnd.reg 746, PTX.Opnd.imm 17408] } } :=
  codeSlice_at shardCode_ok (i := 248) (by kernel_rfl)

theorem code_249 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[249]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 740 0 (PTX.Opnd.reg 927) [PTX.Opnd.reg 737, PTX.Opnd.reg 741]
        750 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 249) (by kernel_rfl)

theorem code_250 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[250]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 742],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 250) (by kernel_rfl)

theorem code_251 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[251]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 749], srcs := [PTX.Opnd.reg 742, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 251) (by kernel_rfl)

theorem code_252 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[252]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 744], srcs := [PTX.Opnd.reg 51, PTX.Opnd.reg 749] } } :=
  codeSlice_at shardCode_ok (i := 252) (by kernel_rfl)

theorem code_253 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[253]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 743], srcs := [PTX.Opnd.reg 746, PTX.Opnd.imm 132096] } } :=
  codeSlice_at shardCode_ok (i := 253) (by kernel_rfl)

theorem code_254 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[254]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 743 0 (PTX.Opnd.reg 928) [PTX.Opnd.reg 737, PTX.Opnd.reg 744]
        750 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 254) (by kernel_rfl)

theorem code_255 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[255]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 745],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 255) (by kernel_rfl)

theorem code_256 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[256]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 30], srcs := [PTX.Opnd.reg 745, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 256) (by kernel_rfl)

theorem code_257 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[257]? = some
    { guard := some (30, false), op := PTX.Op.bra 260 false } :=
  codeSlice_at shardCode_ok (i := 257) (by kernel_rfl)

theorem code_258 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[258]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 751],
          srcs := [PTX.Opnd.imm 98304] } } :=
  codeSlice_at shardCode_ok (i := 258) (by kernel_rfl)

theorem code_259 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[259]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 750 0 (PTX.Opnd.reg 751) (PTX.Opnd.imm 1) true true
        (PTX.MbarScope.cta) none } :=
  codeSlice_at shardCode_ok (i := 259) (by kernel_rfl)

theorem code_260 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[260]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 766],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 260) (by kernel_rfl)

theorem code_261 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[261]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 752], srcs := [PTX.Opnd.reg 766, PTX.Opnd.imm 48] } } :=
  codeSlice_at shardCode_ok (i := 261) (by kernel_rfl)

theorem code_262 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[262]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 753],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 262) (by kernel_rfl)

theorem code_263 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[263]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 754],
          srcs := [PTX.Opnd.imm 10000000] } } :=
  codeSlice_at shardCode_ok (i := 263) (by kernel_rfl)

theorem code_264 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[264]? = some
    { guard := none,
      op := PTX.Op.mbarWait 983 752 0 (PTX.Opnd.reg 753) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 264) (by kernel_rfl)

theorem code_265 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[265]? = some
    { guard := some (983, false), op := PTX.Op.bra 267 true } :=
  codeSlice_at shardCode_ok (i := 265) (by kernel_rfl)

theorem code_266 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[266]? = some
    { guard := none, op := PTX.Op.bra 264 true } :=
  codeSlice_at shardCode_ok (i := 266) (by kernel_rfl)

theorem code_267 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[267]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 757], srcs := [PTX.Opnd.reg 680, PTX.Opnd.imm 256] } } :=
  codeSlice_at shardCode_ok (i := 267) (by kernel_rfl)

theorem code_268 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[268]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 755],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 268) (by kernel_rfl)

theorem code_269 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[269]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 767], srcs := [PTX.Opnd.reg 755, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 269) (by kernel_rfl)

theorem code_270 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[270]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 758], srcs := [PTX.Opnd.reg 49, PTX.Opnd.reg 767] } } :=
  codeSlice_at shardCode_ok (i := 270) (by kernel_rfl)

theorem code_271 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[271]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 756], srcs := [PTX.Opnd.reg 766, PTX.Opnd.imm 33792] } } :=
  codeSlice_at shardCode_ok (i := 271) (by kernel_rfl)

theorem code_272 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[272]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 756 0 (PTX.Opnd.reg 927) [PTX.Opnd.reg 757, PTX.Opnd.reg 758]
        770 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 272) (by kernel_rfl)

theorem code_273 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[273]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 759],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 273) (by kernel_rfl)

theorem code_274 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[274]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 768], srcs := [PTX.Opnd.reg 759, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 274) (by kernel_rfl)

theorem code_275 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[275]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 761], srcs := [PTX.Opnd.reg 50, PTX.Opnd.reg 768] } } :=
  codeSlice_at shardCode_ok (i := 275) (by kernel_rfl)

theorem code_276 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[276]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 760], srcs := [PTX.Opnd.reg 766, PTX.Opnd.imm 50176] } } :=
  codeSlice_at shardCode_ok (i := 276) (by kernel_rfl)

theorem code_277 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[277]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 760 0 (PTX.Opnd.reg 927) [PTX.Opnd.reg 757, PTX.Opnd.reg 761]
        770 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 277) (by kernel_rfl)

theorem code_278 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[278]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 762],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 278) (by kernel_rfl)

theorem code_279 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[279]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 769], srcs := [PTX.Opnd.reg 762, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 279) (by kernel_rfl)

theorem code_280 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[280]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 764], srcs := [PTX.Opnd.reg 51, PTX.Opnd.reg 769] } } :=
  codeSlice_at shardCode_ok (i := 280) (by kernel_rfl)

theorem code_281 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[281]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 763], srcs := [PTX.Opnd.reg 766, PTX.Opnd.imm 148480] } } :=
  codeSlice_at shardCode_ok (i := 281) (by kernel_rfl)

theorem code_282 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[282]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 763 0 (PTX.Opnd.reg 928) [PTX.Opnd.reg 757, PTX.Opnd.reg 764]
        770 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 282) (by kernel_rfl)

theorem code_283 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[283]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 765],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 283) (by kernel_rfl)

theorem code_284 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[284]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 31], srcs := [PTX.Opnd.reg 765, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 284) (by kernel_rfl)

theorem code_285 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[285]? = some
    { guard := some (31, false), op := PTX.Op.bra 288 false } :=
  codeSlice_at shardCode_ok (i := 285) (by kernel_rfl)

theorem code_286 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[286]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 771],
          srcs := [PTX.Opnd.imm 98304] } } :=
  codeSlice_at shardCode_ok (i := 286) (by kernel_rfl)

theorem code_287 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[287]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 770 0 (PTX.Opnd.reg 771) (PTX.Opnd.imm 1) true true
        (PTX.MbarScope.cta) none } :=
  codeSlice_at shardCode_ok (i := 287) (by kernel_rfl)

theorem code_288 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[288]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 786],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 288) (by kernel_rfl)

theorem code_289 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[289]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 772], srcs := [PTX.Opnd.reg 786, PTX.Opnd.imm 56] } } :=
  codeSlice_at shardCode_ok (i := 289) (by kernel_rfl)

theorem code_290 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[290]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 773],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 290) (by kernel_rfl)

theorem code_291 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[291]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 774],
          srcs := [PTX.Opnd.imm 10000000] } } :=
  codeSlice_at shardCode_ok (i := 291) (by kernel_rfl)

theorem code_292 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[292]? = some
    { guard := none,
      op := PTX.Op.mbarWait 984 772 0 (PTX.Opnd.reg 773) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 292) (by kernel_rfl)

theorem code_293 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[293]? = some
    { guard := some (984, false), op := PTX.Op.bra 295 true } :=
  codeSlice_at shardCode_ok (i := 293) (by kernel_rfl)

theorem code_294 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[294]? = some
    { guard := none, op := PTX.Op.bra 292 true } :=
  codeSlice_at shardCode_ok (i := 294) (by kernel_rfl)

theorem code_295 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[295]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 777], srcs := [PTX.Opnd.reg 680, PTX.Opnd.imm 320] } } :=
  codeSlice_at shardCode_ok (i := 295) (by kernel_rfl)

theorem code_296 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[296]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 775],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 296) (by kernel_rfl)

theorem code_297 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[297]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 787], srcs := [PTX.Opnd.reg 775, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 297) (by kernel_rfl)

theorem code_298 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[298]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 778], srcs := [PTX.Opnd.reg 49, PTX.Opnd.reg 787] } } :=
  codeSlice_at shardCode_ok (i := 298) (by kernel_rfl)

theorem code_299 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[299]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 776], srcs := [PTX.Opnd.reg 786, PTX.Opnd.imm 66560] } } :=
  codeSlice_at shardCode_ok (i := 299) (by kernel_rfl)

theorem code_300 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[300]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 776 0 (PTX.Opnd.reg 927) [PTX.Opnd.reg 777, PTX.Opnd.reg 778]
        790 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 300) (by kernel_rfl)

theorem code_301 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[301]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 779],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 301) (by kernel_rfl)

theorem code_302 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[302]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 788], srcs := [PTX.Opnd.reg 779, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 302) (by kernel_rfl)

theorem code_303 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[303]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 781], srcs := [PTX.Opnd.reg 50, PTX.Opnd.reg 788] } } :=
  codeSlice_at shardCode_ok (i := 303) (by kernel_rfl)

theorem code_304 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[304]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 780], srcs := [PTX.Opnd.reg 786, PTX.Opnd.imm 82944] } } :=
  codeSlice_at shardCode_ok (i := 304) (by kernel_rfl)

theorem code_305 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[305]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 780 0 (PTX.Opnd.reg 927) [PTX.Opnd.reg 777, PTX.Opnd.reg 781]
        790 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 305) (by kernel_rfl)

theorem code_306 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[306]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 782],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 306) (by kernel_rfl)

theorem code_307 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[307]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 789], srcs := [PTX.Opnd.reg 782, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 307) (by kernel_rfl)

theorem code_308 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[308]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 784], srcs := [PTX.Opnd.reg 51, PTX.Opnd.reg 789] } } :=
  codeSlice_at shardCode_ok (i := 308) (by kernel_rfl)

theorem code_309 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[309]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 783], srcs := [PTX.Opnd.reg 786, PTX.Opnd.imm 164864] } } :=
  codeSlice_at shardCode_ok (i := 309) (by kernel_rfl)

theorem code_310 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[310]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 783 0 (PTX.Opnd.reg 928) [PTX.Opnd.reg 777, PTX.Opnd.reg 784]
        790 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 310) (by kernel_rfl)

theorem code_311 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[311]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 785],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 311) (by kernel_rfl)

theorem code_312 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[312]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 32], srcs := [PTX.Opnd.reg 785, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 312) (by kernel_rfl)

theorem code_313 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[313]? = some
    { guard := some (32, false), op := PTX.Op.bra 316 false } :=
  codeSlice_at shardCode_ok (i := 313) (by kernel_rfl)

theorem code_314 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[314]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 791],
          srcs := [PTX.Opnd.imm 98304] } } :=
  codeSlice_at shardCode_ok (i := 314) (by kernel_rfl)

theorem code_315 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[315]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 790 0 (PTX.Opnd.reg 791) (PTX.Opnd.imm 1) true true
        (PTX.MbarScope.cta) none } :=
  codeSlice_at shardCode_ok (i := 315) (by kernel_rfl)

theorem code_316 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[316]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 806],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 316) (by kernel_rfl)

theorem code_317 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[317]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 792], srcs := [PTX.Opnd.reg 806, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 317) (by kernel_rfl)

theorem code_318 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[318]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 793],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 318) (by kernel_rfl)

theorem code_319 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[319]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 794],
          srcs := [PTX.Opnd.imm 10000000] } } :=
  codeSlice_at shardCode_ok (i := 319) (by kernel_rfl)

theorem code_320 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[320]? = some
    { guard := none,
      op := PTX.Op.mbarWait 985 792 0 (PTX.Opnd.reg 793) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 320) (by kernel_rfl)

theorem code_321 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[321]? = some
    { guard := some (985, false), op := PTX.Op.bra 323 true } :=
  codeSlice_at shardCode_ok (i := 321) (by kernel_rfl)

theorem code_322 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[322]? = some
    { guard := none, op := PTX.Op.bra 320 true } :=
  codeSlice_at shardCode_ok (i := 322) (by kernel_rfl)

theorem code_323 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[323]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 797], srcs := [PTX.Opnd.reg 680, PTX.Opnd.imm 384] } } :=
  codeSlice_at shardCode_ok (i := 323) (by kernel_rfl)

theorem code_324 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[324]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 795],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 324) (by kernel_rfl)

theorem code_325 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[325]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 807], srcs := [PTX.Opnd.reg 795, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 325) (by kernel_rfl)

theorem code_326 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[326]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 798], srcs := [PTX.Opnd.reg 49, PTX.Opnd.reg 807] } } :=
  codeSlice_at shardCode_ok (i := 326) (by kernel_rfl)

theorem code_327 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[327]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 796], srcs := [PTX.Opnd.reg 806, PTX.Opnd.imm 99328] } } :=
  codeSlice_at shardCode_ok (i := 327) (by kernel_rfl)

theorem code_328 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[328]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 796 0 (PTX.Opnd.reg 927) [PTX.Opnd.reg 797, PTX.Opnd.reg 798]
        810 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 328) (by kernel_rfl)

theorem code_329 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[329]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 799],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 329) (by kernel_rfl)

theorem code_330 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[330]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 808], srcs := [PTX.Opnd.reg 799, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 330) (by kernel_rfl)

theorem code_331 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[331]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 801], srcs := [PTX.Opnd.reg 50, PTX.Opnd.reg 808] } } :=
  codeSlice_at shardCode_ok (i := 331) (by kernel_rfl)

theorem code_332 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[332]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 800], srcs := [PTX.Opnd.reg 806, PTX.Opnd.imm 115712] } } :=
  codeSlice_at shardCode_ok (i := 332) (by kernel_rfl)

theorem code_333 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[333]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 800 0 (PTX.Opnd.reg 927) [PTX.Opnd.reg 797, PTX.Opnd.reg 801]
        810 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 333) (by kernel_rfl)

theorem code_334 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[334]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 802],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 334) (by kernel_rfl)

theorem code_335 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[335]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 809], srcs := [PTX.Opnd.reg 802, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 335) (by kernel_rfl)

theorem code_336 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[336]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 804], srcs := [PTX.Opnd.reg 51, PTX.Opnd.reg 809] } } :=
  codeSlice_at shardCode_ok (i := 336) (by kernel_rfl)

theorem code_337 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[337]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 803], srcs := [PTX.Opnd.reg 806, PTX.Opnd.imm 181248] } } :=
  codeSlice_at shardCode_ok (i := 337) (by kernel_rfl)

theorem code_338 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[338]? = some
    { guard := none,
      op := PTX.Op.cpTensor true true 803 0 (PTX.Opnd.reg 928) [PTX.Opnd.reg 797, PTX.Opnd.reg 804]
        810 0 none (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 338) (by kernel_rfl)

theorem code_339 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[339]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 805],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 339) (by kernel_rfl)

theorem code_340 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[340]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 33], srcs := [PTX.Opnd.reg 805, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 340) (by kernel_rfl)

theorem code_341 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[341]? = some
    { guard := some (33, false), op := PTX.Op.bra 344 false } :=
  codeSlice_at shardCode_ok (i := 341) (by kernel_rfl)

theorem code_342 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[342]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 811],
          srcs := [PTX.Opnd.imm 98304] } } :=
  codeSlice_at shardCode_ok (i := 342) (by kernel_rfl)

theorem code_343 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[343]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 810 0 (PTX.Opnd.reg 811) (PTX.Opnd.imm 1) true true
        (PTX.MbarScope.cta) none } :=
  codeSlice_at shardCode_ok (i := 343) (by kernel_rfl)

theorem code_344 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[344]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 877], srcs := [PTX.Opnd.reg 877, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 344) (by kernel_rfl)

theorem code_345 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[345]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 34], srcs := [PTX.Opnd.reg 877, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 345) (by kernel_rfl)

theorem code_346 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[346]? = some
    { guard := some (34, false), op := PTX.Op.bra 115 false } :=
  codeSlice_at shardCode_ok (i := 346) (by kernel_rfl)

theorem code_347 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[347]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 821],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 347) (by kernel_rfl)

theorem code_348 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[348]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 812], srcs := [PTX.Opnd.reg 821, PTX.Opnd.imm 104] } } :=
  codeSlice_at shardCode_ok (i := 348) (by kernel_rfl)

theorem code_349 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[349]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 813],
          srcs := [PTX.Opnd.imm 10000000] } } :=
  codeSlice_at shardCode_ok (i := 349) (by kernel_rfl)

theorem code_350 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[350]? = some
    { guard := none,
      op := PTX.Op.mbarWait 986 812 0 (PTX.Opnd.reg 876) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 350) (by kernel_rfl)

theorem code_351 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[351]? = some
    { guard := some (986, false), op := PTX.Op.bra 353 true } :=
  codeSlice_at shardCode_ok (i := 351) (by kernel_rfl)

theorem code_352 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[352]? = some
    { guard := none, op := PTX.Op.bra 350 true } :=
  codeSlice_at shardCode_ok (i := 352) (by kernel_rfl)

theorem code_353 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[353]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 814], srcs := [PTX.Opnd.reg 821, PTX.Opnd.imm 144] } } :=
  codeSlice_at shardCode_ok (i := 353) (by kernel_rfl)

theorem code_354 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[354]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.acquire, scope := some (PTX.MbarScope.cta),
          elem := PTX.DType.int (PTX.IType.b) 128, vec := 1, ext := PTX.MemExt.same, nc := false,
          noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 814 32, off := 0 }, dsts := [some 972], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 354) (by kernel_rfl)

theorem code_355 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[355]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 128,
          dsts := [some 929, some 930], srcs := [PTX.Opnd.reg 972] } } :=
  codeSlice_at shardCode_ok (i := 355) (by kernel_rfl)

theorem code_356 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[356]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 128, dsts := [some 973],
          srcs := [PTX.Opnd.reg 929, PTX.Opnd.reg 930] } } :=
  codeSlice_at shardCode_ok (i := 356) (by kernel_rfl)

theorem code_357 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[357]? = some
    { guard := none, op := PTX.Op.clcQuery (PTX.ClcQuery.isCanceled) 987 (PTX.Opnd.reg 973) } :=
  codeSlice_at shardCode_ok (i := 357) (by kernel_rfl)

theorem code_358 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[358]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 816], srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 987] } } :=
  codeSlice_at shardCode_ok (i := 358) (by kernel_rfl)

theorem code_359 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[359]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 815],
          srcs := [PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 359) (by kernel_rfl)

theorem code_360 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[360]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 988], srcs := [PTX.Opnd.reg 816, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 360) (by kernel_rfl)

theorem code_361 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[361]? = some
    { guard := some (988, false),
      op := PTX.Op.clcQuery (PTX.ClcQuery.first (PTX.ClcDim.x)) 815 (PTX.Opnd.reg 973) } :=
  codeSlice_at shardCode_ok (i := 361) (by kernel_rfl)

theorem code_362 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[362]? = some
    { guard := none,
      op := PTX.Op.fence (PTX.FenceInstr.proxy
          (PTX.ProxyFence.async (some (PTX.StateSpace.shared (PTX.SharedWindow.cta)))) none
          none) } :=
  codeSlice_at shardCode_ok (i := 362) (by kernel_rfl)

theorem code_363 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[363]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 817], srcs := [PTX.Opnd.reg 821, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 363) (by kernel_rfl)

theorem code_364 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[364]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 818],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 364) (by kernel_rfl)

theorem code_365 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[365]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.mapa false 32 819 (PTX.Opnd.reg 817) (PTX.Opnd.reg 818)) } :=
  codeSlice_at shardCode_ok (i := 365) (by kernel_rfl)

theorem code_366 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[366]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 820],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 366) (by kernel_rfl)

theorem code_367 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[367]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 989], srcs := [PTX.Opnd.reg 820, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 367) (by kernel_rfl)

theorem code_368 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[368]? = some
    { guard := some (989, false),
      op := PTX.Op.mbarArrive 819 0 (PTX.Opnd.imm 0) (PTX.Opnd.imm 1) true true (PTX.MbarScope.cta)
        none } :=
  codeSlice_at shardCode_ok (i := 368) (by kernel_rfl)

theorem code_369 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[369]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 35], srcs := [PTX.Opnd.reg 815, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 369) (by kernel_rfl)

theorem code_370 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[370]? = some
    { guard := some (35, false), op := PTX.Op.bra 382 false } :=
  codeSlice_at shardCode_ok (i := 370) (by kernel_rfl)

theorem code_371 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[371]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 36], srcs := [PTX.Opnd.reg 815, PTX.Opnd.imm 1023] } } :=
  codeSlice_at shardCode_ok (i := 371) (by kernel_rfl)

theorem code_372 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[372]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 878],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 372) (by kernel_rfl)

theorem code_373 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[373]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 879],
          srcs := [PTX.Opnd.reg 878] } } :=
  codeSlice_at shardCode_ok (i := 373) (by kernel_rfl)

theorem code_374 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[374]? = some
    { guard := some (36, false), op := PTX.Op.bra 382 false } :=
  codeSlice_at shardCode_ok (i := 374) (by kernel_rfl)

theorem code_375 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[375]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 822], srcs := [PTX.Opnd.reg 815, PTX.Opnd.imm 6] } } :=
  codeSlice_at shardCode_ok (i := 375) (by kernel_rfl)

theorem code_376 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[376]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 823], srcs := [PTX.Opnd.reg 822, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 376) (by kernel_rfl)

theorem code_377 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[377]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 824], srcs := [PTX.Opnd.reg 815, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 377) (by kernel_rfl)

theorem code_378 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[378]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 825], srcs := [PTX.Opnd.reg 824, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 378) (by kernel_rfl)

theorem code_379 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[379]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 879], srcs := [PTX.Opnd.reg 823, PTX.Opnd.reg 825] } } :=
  codeSlice_at shardCode_ok (i := 379) (by kernel_rfl)

theorem code_380 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[380]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 826], srcs := [PTX.Opnd.reg 815, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 380) (by kernel_rfl)

theorem code_381 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[381]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 878], srcs := [PTX.Opnd.reg 826, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 381) (by kernel_rfl)

theorem code_382 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[382]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 37], srcs := [PTX.Opnd.reg 815, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 382) (by kernel_rfl)

theorem code_383 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[383]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 876], srcs := [PTX.Opnd.reg 876, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 383) (by kernel_rfl)

theorem code_384 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[384]? = some
    { guard := some (37, false), op := PTX.Op.bra 111 false } :=
  codeSlice_at shardCode_ok (i := 384) (by kernel_rfl)

theorem code_385 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[385]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 833],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 385) (by kernel_rfl)

theorem code_386 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[386]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 827], srcs := [PTX.Opnd.reg 833, PTX.Opnd.imm 40] } } :=
  codeSlice_at shardCode_ok (i := 386) (by kernel_rfl)

theorem code_387 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[387]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 828],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 387) (by kernel_rfl)

theorem code_388 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[388]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 829],
          srcs := [PTX.Opnd.imm 10000000] } } :=
  codeSlice_at shardCode_ok (i := 388) (by kernel_rfl)

theorem code_389 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[389]? = some
    { guard := none,
      op := PTX.Op.mbarWait 990 827 0 (PTX.Opnd.reg 828) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 389) (by kernel_rfl)

theorem code_390 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[390]? = some
    { guard := some (990, false), op := PTX.Op.bra 392 true } :=
  codeSlice_at shardCode_ok (i := 390) (by kernel_rfl)

theorem code_391 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[391]? = some
    { guard := none, op := PTX.Op.bra 389 true } :=
  codeSlice_at shardCode_ok (i := 391) (by kernel_rfl)

theorem code_392 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[392]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 830], srcs := [PTX.Opnd.reg 833, PTX.Opnd.imm 48] } } :=
  codeSlice_at shardCode_ok (i := 392) (by kernel_rfl)

theorem code_393 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[393]? = some
    { guard := none,
      op := PTX.Op.mbarWait 991 830 0 (PTX.Opnd.reg 828) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 393) (by kernel_rfl)

theorem code_394 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[394]? = some
    { guard := some (991, false), op := PTX.Op.bra 396 true } :=
  codeSlice_at shardCode_ok (i := 394) (by kernel_rfl)

theorem code_395 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[395]? = some
    { guard := none, op := PTX.Op.bra 393 true } :=
  codeSlice_at shardCode_ok (i := 395) (by kernel_rfl)

theorem code_396 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[396]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 831], srcs := [PTX.Opnd.reg 833, PTX.Opnd.imm 56] } } :=
  codeSlice_at shardCode_ok (i := 396) (by kernel_rfl)

theorem code_397 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[397]? = some
    { guard := none,
      op := PTX.Op.mbarWait 992 831 0 (PTX.Opnd.reg 828) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 397) (by kernel_rfl)

theorem code_398 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[398]? = some
    { guard := some (992, false), op := PTX.Op.bra 400 true } :=
  codeSlice_at shardCode_ok (i := 398) (by kernel_rfl)

theorem code_399 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[399]? = some
    { guard := none, op := PTX.Op.bra 397 true } :=
  codeSlice_at shardCode_ok (i := 399) (by kernel_rfl)

theorem code_400 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[400]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 832], srcs := [PTX.Opnd.reg 833, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 400) (by kernel_rfl)

theorem code_401 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[401]? = some
    { guard := none,
      op := PTX.Op.mbarWait 993 832 0 (PTX.Opnd.reg 828) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 401) (by kernel_rfl)

theorem code_402 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[402]? = some
    { guard := some (993, false), op := PTX.Op.bra 404 true } :=
  codeSlice_at shardCode_ok (i := 402) (by kernel_rfl)

theorem code_403 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[403]? = some
    { guard := none, op := PTX.Op.bra 401 true } :=
  codeSlice_at shardCode_ok (i := 403) (by kernel_rfl)

theorem code_404 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[404]? = some
    { guard := none, op := PTX.Op.bra 1087 true } :=
  codeSlice_at shardCode_ok (i := 404) (by kernel_rfl)

theorem code_405 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[405]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 630],
          srcs := [PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 405) (by kernel_rfl)

theorem code_406 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[406]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 629],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 406) (by kernel_rfl)

theorem code_407 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[407]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [none, some 994], srcs := [],
          mask := some (PTX.Opnd.reg 630) } } :=
  codeSlice_at shardCode_ok (i := 407) (by kernel_rfl)

theorem code_408 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[408]? = some
    { guard := some (994, false),
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.s) 32, dsts := [some 629],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 408) (by kernel_rfl)

theorem code_409 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[409]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 22], srcs := [PTX.Opnd.reg 629, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 409) (by kernel_rfl)

theorem code_410 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[410]? = some
    { guard := some (22, false), op := PTX.Op.bra 1087 false } :=
  codeSlice_at shardCode_ok (i := 410) (by kernel_rfl)

theorem code_411 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[411]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 881],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 411) (by kernel_rfl)

theorem code_412 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[412]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 880],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 412) (by kernel_rfl)

theorem code_413 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[413]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 631],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 413) (by kernel_rfl)

theorem code_414 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[414]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 23], srcs := [PTX.Opnd.reg 631, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 414) (by kernel_rfl)

theorem code_415 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[415]? = some
    { guard := some (23, false), op := PTX.Op.bra 426 false } :=
  codeSlice_at shardCode_ok (i := 415) (by kernel_rfl)

theorem code_416 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[416]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 636],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 416) (by kernel_rfl)

theorem code_417 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[417]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 632], srcs := [PTX.Opnd.reg 636, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 417) (by kernel_rfl)

theorem code_418 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[418]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 633],
          srcs := [PTX.Opnd.imm 10000000] } } :=
  codeSlice_at shardCode_ok (i := 418) (by kernel_rfl)

theorem code_419 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[419]? = some
    { guard := none,
      op := PTX.Op.mbarWait 995 632 0 (PTX.Opnd.reg 881) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 419) (by kernel_rfl)

theorem code_420 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[420]? = some
    { guard := some (995, false), op := PTX.Op.bra 422 true } :=
  codeSlice_at shardCode_ok (i := 420) (by kernel_rfl)

theorem code_421 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[421]? = some
    { guard := none, op := PTX.Op.bra 419 true } :=
  codeSlice_at shardCode_ok (i := 421) (by kernel_rfl)

theorem code_422 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[422]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 881], srcs := [PTX.Opnd.reg 881, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 422) (by kernel_rfl)

theorem code_423 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[423]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 634], srcs := [PTX.Opnd.reg 636, PTX.Opnd.imm 144] } } :=
  codeSlice_at shardCode_ok (i := 423) (by kernel_rfl)

theorem code_424 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[424]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 635], srcs := [PTX.Opnd.reg 636, PTX.Opnd.imm 104] } } :=
  codeSlice_at shardCode_ok (i := 424) (by kernel_rfl)

theorem code_425 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[425]? = some
    { guard := none, op := PTX.Op.clcTryCancel true 634 0 635 0 } :=
  codeSlice_at shardCode_ok (i := 425) (by kernel_rfl)

theorem code_426 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[426]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 647],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 426) (by kernel_rfl)

theorem code_427 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[427]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 637], srcs := [PTX.Opnd.reg 647, PTX.Opnd.imm 104] } } :=
  codeSlice_at shardCode_ok (i := 427) (by kernel_rfl)

theorem code_428 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[428]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 638],
          srcs := [PTX.Opnd.imm 16] } } :=
  codeSlice_at shardCode_ok (i := 428) (by kernel_rfl)

theorem code_429 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[429]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 637 0 (PTX.Opnd.reg 638) (PTX.Opnd.imm 1) false true
        (PTX.MbarScope.cta) none } :=
  codeSlice_at shardCode_ok (i := 429) (by kernel_rfl)

theorem code_430 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[430]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 639],
          srcs := [PTX.Opnd.imm 10000000] } } :=
  codeSlice_at shardCode_ok (i := 430) (by kernel_rfl)

theorem code_431 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[431]? = some
    { guard := none,
      op := PTX.Op.mbarWait 996 637 0 (PTX.Opnd.reg 880) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 431) (by kernel_rfl)

theorem code_432 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[432]? = some
    { guard := some (996, false), op := PTX.Op.bra 434 true } :=
  codeSlice_at shardCode_ok (i := 432) (by kernel_rfl)

theorem code_433 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[433]? = some
    { guard := none, op := PTX.Op.bra 431 true } :=
  codeSlice_at shardCode_ok (i := 433) (by kernel_rfl)

theorem code_434 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[434]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 880], srcs := [PTX.Opnd.reg 880, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 434) (by kernel_rfl)

theorem code_435 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[435]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 640], srcs := [PTX.Opnd.reg 647, PTX.Opnd.imm 144] } } :=
  codeSlice_at shardCode_ok (i := 435) (by kernel_rfl)

theorem code_436 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[436]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.acquire, scope := some (PTX.MbarScope.cta),
          elem := PTX.DType.int (PTX.IType.b) 128, vec := 1, ext := PTX.MemExt.same, nc := false,
          noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 640 32, off := 0 }, dsts := [some 970], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 436) (by kernel_rfl)

theorem code_437 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[437]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 128,
          dsts := [some 923, some 924], srcs := [PTX.Opnd.reg 970] } } :=
  codeSlice_at shardCode_ok (i := 437) (by kernel_rfl)

theorem code_438 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[438]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 128, dsts := [some 971],
          srcs := [PTX.Opnd.reg 923, PTX.Opnd.reg 924] } } :=
  codeSlice_at shardCode_ok (i := 438) (by kernel_rfl)

theorem code_439 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[439]? = some
    { guard := none, op := PTX.Op.clcQuery (PTX.ClcQuery.isCanceled) 997 (PTX.Opnd.reg 971) } :=
  codeSlice_at shardCode_ok (i := 439) (by kernel_rfl)

theorem code_440 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[440]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 642], srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 997] } } :=
  codeSlice_at shardCode_ok (i := 440) (by kernel_rfl)

theorem code_441 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[441]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 641],
          srcs := [PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 441) (by kernel_rfl)

theorem code_442 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[442]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 998], srcs := [PTX.Opnd.reg 642, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 442) (by kernel_rfl)

theorem code_443 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[443]? = some
    { guard := some (998, false),
      op := PTX.Op.clcQuery (PTX.ClcQuery.first (PTX.ClcDim.x)) 641 (PTX.Opnd.reg 971) } :=
  codeSlice_at shardCode_ok (i := 443) (by kernel_rfl)

theorem code_444 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[444]? = some
    { guard := none,
      op := PTX.Op.fence (PTX.FenceInstr.proxy
          (PTX.ProxyFence.async (some (PTX.StateSpace.shared (PTX.SharedWindow.cta)))) none
          none) } :=
  codeSlice_at shardCode_ok (i := 444) (by kernel_rfl)

theorem code_445 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[445]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 643], srcs := [PTX.Opnd.reg 647, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 445) (by kernel_rfl)

theorem code_446 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[446]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 644],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 446) (by kernel_rfl)

theorem code_447 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[447]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.mapa false 32 645 (PTX.Opnd.reg 643) (PTX.Opnd.reg 644)) } :=
  codeSlice_at shardCode_ok (i := 447) (by kernel_rfl)

theorem code_448 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[448]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 646],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 448) (by kernel_rfl)

theorem code_449 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[449]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 999], srcs := [PTX.Opnd.reg 646, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 449) (by kernel_rfl)

theorem code_450 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[450]? = some
    { guard := some (999, false),
      op := PTX.Op.mbarArrive 645 0 (PTX.Opnd.imm 0) (PTX.Opnd.imm 1) true true (PTX.MbarScope.cta)
        none } :=
  codeSlice_at shardCode_ok (i := 450) (by kernel_rfl)

theorem code_451 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[451]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 24], srcs := [PTX.Opnd.reg 641, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 451) (by kernel_rfl)

theorem code_452 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[452]? = some
    { guard := some (24, false), op := PTX.Op.bra 1087 false } :=
  codeSlice_at shardCode_ok (i := 452) (by kernel_rfl)

theorem code_453 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[453]? = some
    { guard := none, op := PTX.Op.bra 413 true } :=
  codeSlice_at shardCode_ok (i := 453) (by kernel_rfl)

theorem code_454 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[454]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 834],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 454) (by kernel_rfl)

theorem code_455 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[455]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 38], srcs := [PTX.Opnd.reg 834, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 455) (by kernel_rfl)

theorem code_456 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[456]? = some
    { guard := some (38, false), op := PTX.Op.bra 1087 false } :=
  codeSlice_at shardCode_ok (i := 456) (by kernel_rfl)

theorem code_457 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[457]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 836],
          srcs := [PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 457) (by kernel_rfl)

theorem code_458 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[458]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 835],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 458) (by kernel_rfl)

theorem code_459 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[459]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [none, some 1000], srcs := [],
          mask := some (PTX.Opnd.reg 836) } } :=
  codeSlice_at shardCode_ok (i := 459) (by kernel_rfl)

theorem code_460 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[460]? = some
    { guard := some (1000, false),
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.s) 32, dsts := [some 835],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 460) (by kernel_rfl)

theorem code_461 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[461]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 39], srcs := [PTX.Opnd.reg 835, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 461) (by kernel_rfl)

theorem code_462 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[462]? = some
    { guard := some (39, false), op := PTX.Op.bra 1087 false } :=
  codeSlice_at shardCode_ok (i := 462) (by kernel_rfl)

theorem code_463 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[463]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 837],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 463) (by kernel_rfl)

theorem code_464 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[464]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 838], srcs := [PTX.Opnd.reg 837, PTX.Opnd.imm 1024] } } :=
  codeSlice_at shardCode_ok (i := 464) (by kernel_rfl)

theorem code_465 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[465]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 839], srcs := [PTX.Opnd.reg 838, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 465) (by kernel_rfl)

theorem code_466 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[466]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 840], srcs := [PTX.Opnd.reg 839, PTX.Opnd.imm 16320] } } :=
  codeSlice_at shardCode_ok (i := 466) (by kernel_rfl)

theorem code_467 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[467]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 64, src := PTX.DType.int (PTX.IType.u) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 931, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 840] } } :=
  codeSlice_at shardCode_ok (i := 467) (by kernel_rfl)

theorem code_468 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[468]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 897],
          srcs := [PTX.Opnd.reg 931, PTX.Opnd.imm 4611756662049472512] } } :=
  codeSlice_at shardCode_ok (i := 468) (by kernel_rfl)

theorem code_469 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[469]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 841], srcs := [PTX.Opnd.reg 837, PTX.Opnd.imm 132096] } } :=
  codeSlice_at shardCode_ok (i := 469) (by kernel_rfl)

theorem code_470 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[470]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 842], srcs := [PTX.Opnd.reg 841, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 470) (by kernel_rfl)

theorem code_471 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[471]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 843], srcs := [PTX.Opnd.reg 842, PTX.Opnd.imm 16320] } } :=
  codeSlice_at shardCode_ok (i := 471) (by kernel_rfl)

theorem code_472 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[472]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 64, src := PTX.DType.int (PTX.IType.u) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 898, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 843] } } :=
  codeSlice_at shardCode_ok (i := 472) (by kernel_rfl)

theorem code_473 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[473]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 935],
          srcs := [PTX.Opnd.reg 898, PTX.Opnd.imm 4611756662049472512] } } :=
  codeSlice_at shardCode_ok (i := 473) (by kernel_rfl)

theorem code_474 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[474]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 844], srcs := [PTX.Opnd.reg 48, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 474) (by kernel_rfl)

theorem code_475 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[475]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 845], srcs := [PTX.Opnd.reg 844, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 475) (by kernel_rfl)

theorem code_476 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[476]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 846], srcs := [PTX.Opnd.reg 837, PTX.Opnd.reg 845] } } :=
  codeSlice_at shardCode_ok (i := 476) (by kernel_rfl)

theorem code_477 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[477]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 872], srcs := [PTX.Opnd.reg 846, PTX.Opnd.imm 72] } } :=
  codeSlice_at shardCode_ok (i := 477) (by kernel_rfl)

theorem code_478 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[478]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 857], srcs := [PTX.Opnd.reg 846, PTX.Opnd.imm 88] } } :=
  codeSlice_at shardCode_ok (i := 478) (by kernel_rfl)

theorem code_479 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[479]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 847], srcs := [PTX.Opnd.reg 48, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 479) (by kernel_rfl)

theorem code_480 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[480]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 861], srcs := [PTX.Opnd.reg 847, PTX.Opnd.imm 256] } } :=
  codeSlice_at shardCode_ok (i := 480) (by kernel_rfl)

theorem code_481 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[481]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 848], srcs := [PTX.Opnd.reg 48, PTX.Opnd.imm 10] } } :=
  codeSlice_at shardCode_ok (i := 481) (by kernel_rfl)

theorem code_482 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[482]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 52], srcs := [PTX.Opnd.reg 848, PTX.Opnd.imm 1024] } } :=
  codeSlice_at shardCode_ok (i := 482) (by kernel_rfl)

theorem code_483 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[483]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 882],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 483) (by kernel_rfl)

theorem code_484 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[484]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 885],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 484) (by kernel_rfl)

theorem code_485 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[485]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 64, src := PTX.DType.int (PTX.IType.u) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 966, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 52] } } :=
  codeSlice_at shardCode_ok (i := 485) (by kernel_rfl)

theorem code_486 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[486]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 934], srcs := [PTX.Opnd.reg 897, PTX.Opnd.reg 966] } } :=
  codeSlice_at shardCode_ok (i := 486) (by kernel_rfl)

theorem code_487 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[487]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 936], srcs := [PTX.Opnd.reg 934, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 487) (by kernel_rfl)

theorem code_488 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[488]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 937],
          srcs := [PTX.Opnd.reg 898, PTX.Opnd.imm 4611756662049472514] } } :=
  codeSlice_at shardCode_ok (i := 488) (by kernel_rfl)

theorem code_489 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[489]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 938], srcs := [PTX.Opnd.reg 934, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 489) (by kernel_rfl)

theorem code_490 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[490]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 883],
          srcs := [PTX.Opnd.reg 885] } } :=
  codeSlice_at shardCode_ok (i := 490) (by kernel_rfl)

theorem code_491 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[491]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 858],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 491) (by kernel_rfl)

theorem code_492 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[492]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 849], srcs := [PTX.Opnd.reg 858, PTX.Opnd.imm 104] } } :=
  codeSlice_at shardCode_ok (i := 492) (by kernel_rfl)

theorem code_493 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[493]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 850],
          srcs := [PTX.Opnd.imm 10000000] } } :=
  codeSlice_at shardCode_ok (i := 493) (by kernel_rfl)

theorem code_494 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[494]? = some
    { guard := none,
      op := PTX.Op.mbarWait 1001 849 0 (PTX.Opnd.reg 883) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 494) (by kernel_rfl)

theorem code_495 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[495]? = some
    { guard := some (1001, false), op := PTX.Op.bra 497 true } :=
  codeSlice_at shardCode_ok (i := 495) (by kernel_rfl)

theorem code_496 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[496]? = some
    { guard := none, op := PTX.Op.bra 494 true } :=
  codeSlice_at shardCode_ok (i := 496) (by kernel_rfl)

theorem code_497 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[497]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 851], srcs := [PTX.Opnd.reg 858, PTX.Opnd.imm 144] } } :=
  codeSlice_at shardCode_ok (i := 497) (by kernel_rfl)

theorem code_498 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[498]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.acquire, scope := some (PTX.MbarScope.cta),
          elem := PTX.DType.int (PTX.IType.b) 128, vec := 1, ext := PTX.MemExt.same, nc := false,
          noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 851 32, off := 0 }, dsts := [some 974], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 498) (by kernel_rfl)

theorem code_499 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[499]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 128,
          dsts := [some 932, some 933], srcs := [PTX.Opnd.reg 974] } } :=
  codeSlice_at shardCode_ok (i := 499) (by kernel_rfl)

theorem code_500 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[500]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 128, dsts := [some 975],
          srcs := [PTX.Opnd.reg 932, PTX.Opnd.reg 933] } } :=
  codeSlice_at shardCode_ok (i := 500) (by kernel_rfl)

theorem code_501 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[501]? = some
    { guard := none,
      op := PTX.Op.clcQuery (PTX.ClcQuery.isCanceled) 1002 (PTX.Opnd.reg 975) } :=
  codeSlice_at shardCode_ok (i := 501) (by kernel_rfl)

theorem code_502 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[502]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 853],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 1002] } } :=
  codeSlice_at shardCode_ok (i := 502) (by kernel_rfl)

theorem code_503 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[503]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 852],
          srcs := [PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 503) (by kernel_rfl)

theorem code_504 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[504]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1003], srcs := [PTX.Opnd.reg 853, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 504) (by kernel_rfl)

theorem code_505 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[505]? = some
    { guard := some (1003, false),
      op := PTX.Op.clcQuery (PTX.ClcQuery.first (PTX.ClcDim.x)) 852 (PTX.Opnd.reg 975) } :=
  codeSlice_at shardCode_ok (i := 505) (by kernel_rfl)

theorem code_506 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[506]? = some
    { guard := none,
      op := PTX.Op.fence (PTX.FenceInstr.proxy
          (PTX.ProxyFence.async (some (PTX.StateSpace.shared (PTX.SharedWindow.cta)))) none
          none) } :=
  codeSlice_at shardCode_ok (i := 506) (by kernel_rfl)

theorem code_507 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[507]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 854], srcs := [PTX.Opnd.reg 858, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 507) (by kernel_rfl)

theorem code_508 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[508]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 884],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 508) (by kernel_rfl)

theorem code_509 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[509]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.mapa false 32 855 (PTX.Opnd.reg 854) (PTX.Opnd.reg 884)) } :=
  codeSlice_at shardCode_ok (i := 509) (by kernel_rfl)

theorem code_510 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[510]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 856],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 510) (by kernel_rfl)

theorem code_511 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[511]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1004], srcs := [PTX.Opnd.reg 856, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 511) (by kernel_rfl)

end PTX.Kernels.Fp16Gemm8192.Flow

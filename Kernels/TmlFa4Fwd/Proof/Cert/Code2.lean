-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Cert.Shard2

@[expose] public section

set_option linter.style.longLine false

namespace PTX.Kernels.TmlFa4Fwd.Flow
open PTX PTX.V5.Cert PTX.Kernels.TmlFa4Fwd.Proof.Shard2

theorem code_1024 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1024]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2007], srcs := [PTX.Opnd.reg 1998, PTX.Opnd.imm 2, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 0) rfl

theorem code_1025 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1025]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2008], srcs := [PTX.Opnd.reg 1999, PTX.Opnd.imm 2, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 1) rfl

theorem code_1026 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1026]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7670],
          srcs := [PTX.Opnd.reg 2007, PTX.Opnd.reg 2008] } } :=
  codeSlice_at shardCode_ok (i := 2) rfl

theorem code_1027 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1027]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7671], srcs := [PTX.Opnd.reg 7670, PTX.Opnd.reg 7666] } } :=
  codeSlice_at shardCode_ok (i := 3) rfl

theorem code_1028 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1028]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1125],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 171] } } :=
  codeSlice_at shardCode_ok (i := 4) rfl

theorem code_1029 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1029]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2003 2048 7671 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1125))
        none } :=
  codeSlice_at shardCode_ok (i := 5) rfl

theorem code_1030 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1030]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2003 18432 7671 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1125))
        none } :=
  codeSlice_at shardCode_ok (i := 6) rfl

theorem code_1031 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1031]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 172], srcs := [PTX.Opnd.reg 1997, PTX.Opnd.imm 24] } } :=
  codeSlice_at shardCode_ok (i := 7) rfl

theorem code_1032 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1032]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2009], srcs := [PTX.Opnd.reg 1998, PTX.Opnd.imm 3, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 8) rfl

theorem code_1033 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1033]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2010], srcs := [PTX.Opnd.reg 1999, PTX.Opnd.imm 3, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 9) rfl

theorem code_1034 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1034]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7672],
          srcs := [PTX.Opnd.reg 2009, PTX.Opnd.reg 2010] } } :=
  codeSlice_at shardCode_ok (i := 10) rfl

theorem code_1035 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1035]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7673], srcs := [PTX.Opnd.reg 7672, PTX.Opnd.reg 7666] } } :=
  codeSlice_at shardCode_ok (i := 11) rfl

theorem code_1036 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1036]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1126],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 172] } } :=
  codeSlice_at shardCode_ok (i := 12) rfl

theorem code_1037 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1037]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2006 2048 7673 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1126))
        none } :=
  codeSlice_at shardCode_ok (i := 13) rfl

theorem code_1038 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1038]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2006 18432 7673 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1126))
        none } :=
  codeSlice_at shardCode_ok (i := 14) rfl

theorem code_1039 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1039]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 173], srcs := [PTX.Opnd.reg 1997, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 15) rfl

theorem code_1040 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1040]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2011], srcs := [PTX.Opnd.reg 1998, PTX.Opnd.imm 4, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 16) rfl

theorem code_1041 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1041]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2012], srcs := [PTX.Opnd.reg 1999, PTX.Opnd.imm 4, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 17) rfl

theorem code_1042 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1042]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7674],
          srcs := [PTX.Opnd.reg 2011, PTX.Opnd.reg 2012] } } :=
  codeSlice_at shardCode_ok (i := 18) rfl

theorem code_1043 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1043]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7675], srcs := [PTX.Opnd.reg 7674, PTX.Opnd.reg 7666] } } :=
  codeSlice_at shardCode_ok (i := 19) rfl

theorem code_1044 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1044]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1127],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 173] } } :=
  codeSlice_at shardCode_ok (i := 20) rfl

theorem code_1045 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1045]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2003 4096 7675 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1127))
        none } :=
  codeSlice_at shardCode_ok (i := 21) rfl

theorem code_1046 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1046]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2003 20480 7675 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1127))
        none } :=
  codeSlice_at shardCode_ok (i := 22) rfl

theorem code_1047 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1047]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 174], srcs := [PTX.Opnd.reg 1997, PTX.Opnd.imm 40] } } :=
  codeSlice_at shardCode_ok (i := 23) rfl

theorem code_1048 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1048]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2013], srcs := [PTX.Opnd.reg 1998, PTX.Opnd.imm 5, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 24) rfl

theorem code_1049 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1049]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2014], srcs := [PTX.Opnd.reg 1999, PTX.Opnd.imm 5, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 25) rfl

theorem code_1050 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1050]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7676],
          srcs := [PTX.Opnd.reg 2013, PTX.Opnd.reg 2014] } } :=
  codeSlice_at shardCode_ok (i := 26) rfl

theorem code_1051 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1051]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7677], srcs := [PTX.Opnd.reg 7676, PTX.Opnd.reg 7666] } } :=
  codeSlice_at shardCode_ok (i := 27) rfl

theorem code_1052 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1052]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1128],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 174] } } :=
  codeSlice_at shardCode_ok (i := 28) rfl

theorem code_1053 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1053]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2006 4096 7677 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1128))
        none } :=
  codeSlice_at shardCode_ok (i := 29) rfl

theorem code_1054 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1054]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2006 20480 7677 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1128))
        none } :=
  codeSlice_at shardCode_ok (i := 30) rfl

theorem code_1055 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1055]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 175], srcs := [PTX.Opnd.reg 1997, PTX.Opnd.imm 48] } } :=
  codeSlice_at shardCode_ok (i := 31) rfl

theorem code_1056 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1056]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2015], srcs := [PTX.Opnd.reg 1998, PTX.Opnd.imm 6, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 32) rfl

theorem code_1057 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1057]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2016], srcs := [PTX.Opnd.reg 1999, PTX.Opnd.imm 6, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 33) rfl

theorem code_1058 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1058]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7678],
          srcs := [PTX.Opnd.reg 2015, PTX.Opnd.reg 2016] } } :=
  codeSlice_at shardCode_ok (i := 34) rfl

theorem code_1059 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1059]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7679], srcs := [PTX.Opnd.reg 7678, PTX.Opnd.reg 7666] } } :=
  codeSlice_at shardCode_ok (i := 35) rfl

theorem code_1060 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1060]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1129],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 175] } } :=
  codeSlice_at shardCode_ok (i := 36) rfl

theorem code_1061 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1061]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2003 6144 7679 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1129))
        none } :=
  codeSlice_at shardCode_ok (i := 37) rfl

theorem code_1062 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1062]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2003 22528 7679 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1129))
        none } :=
  codeSlice_at shardCode_ok (i := 38) rfl

theorem code_1063 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1063]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 176], srcs := [PTX.Opnd.reg 1997, PTX.Opnd.imm 56] } } :=
  codeSlice_at shardCode_ok (i := 39) rfl

theorem code_1064 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1064]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2017], srcs := [PTX.Opnd.reg 1998, PTX.Opnd.imm 7, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 40) rfl

theorem code_1065 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1065]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2018], srcs := [PTX.Opnd.reg 1999, PTX.Opnd.imm 7, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 41) rfl

theorem code_1066 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1066]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7680],
          srcs := [PTX.Opnd.reg 2017, PTX.Opnd.reg 2018] } } :=
  codeSlice_at shardCode_ok (i := 42) rfl

theorem code_1067 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1067]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7681], srcs := [PTX.Opnd.reg 7680, PTX.Opnd.reg 7666] } } :=
  codeSlice_at shardCode_ok (i := 43) rfl

theorem code_1068 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1068]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1130],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 176] } } :=
  codeSlice_at shardCode_ok (i := 44) rfl

theorem code_1069 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1069]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2006 6144 7681 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1130))
        none } :=
  codeSlice_at shardCode_ok (i := 45) rfl

theorem code_1070 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1070]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2006 22528 7681 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1130))
        none } :=
  codeSlice_at shardCode_ok (i := 46) rfl

theorem code_1071 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1071]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 177], srcs := [PTX.Opnd.reg 1997, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 47) rfl

theorem code_1072 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1072]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 2, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7293 64, off := 8 }, dsts := [some 2019, some 2020],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 48) rfl

theorem code_1073 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1073]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2021], srcs := [PTX.Opnd.reg 2019, PTX.Opnd.imm 0, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 49) rfl

theorem code_1074 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1074]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2022], srcs := [PTX.Opnd.reg 2020, PTX.Opnd.imm 0, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 50) rfl

theorem code_1075 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1075]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7682],
          srcs := [PTX.Opnd.reg 2021, PTX.Opnd.reg 2022] } } :=
  codeSlice_at shardCode_ok (i := 51) rfl

theorem code_1076 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1076]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7683], srcs := [PTX.Opnd.reg 7682, PTX.Opnd.reg 7666] } } :=
  codeSlice_at shardCode_ok (i := 52) rfl

theorem code_1077 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1077]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1131],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 177] } } :=
  codeSlice_at shardCode_ok (i := 53) rfl

theorem code_1078 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1078]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2003 8192 7683 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1131))
        none } :=
  codeSlice_at shardCode_ok (i := 54) rfl

theorem code_1079 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1079]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2003 24576 7683 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1131))
        none } :=
  codeSlice_at shardCode_ok (i := 55) rfl

theorem code_1080 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1080]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 178], srcs := [PTX.Opnd.reg 1997, PTX.Opnd.imm 72] } } :=
  codeSlice_at shardCode_ok (i := 56) rfl

theorem code_1081 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1081]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2023], srcs := [PTX.Opnd.reg 2019, PTX.Opnd.imm 1, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 57) rfl

theorem code_1082 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1082]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2024], srcs := [PTX.Opnd.reg 2020, PTX.Opnd.imm 1, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 58) rfl

theorem code_1083 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1083]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7684],
          srcs := [PTX.Opnd.reg 2023, PTX.Opnd.reg 2024] } } :=
  codeSlice_at shardCode_ok (i := 59) rfl

theorem code_1084 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1084]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7685], srcs := [PTX.Opnd.reg 7684, PTX.Opnd.reg 7666] } } :=
  codeSlice_at shardCode_ok (i := 60) rfl

theorem code_1085 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1085]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1132],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 178] } } :=
  codeSlice_at shardCode_ok (i := 61) rfl

theorem code_1086 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1086]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2006 8192 7685 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1132))
        none } :=
  codeSlice_at shardCode_ok (i := 62) rfl

theorem code_1087 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1087]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2006 24576 7685 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1132))
        none } :=
  codeSlice_at shardCode_ok (i := 63) rfl

theorem code_1088 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1088]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 179], srcs := [PTX.Opnd.reg 1997, PTX.Opnd.imm 80] } } :=
  codeSlice_at shardCode_ok (i := 64) rfl

theorem code_1089 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1089]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2025], srcs := [PTX.Opnd.reg 2019, PTX.Opnd.imm 2, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 65) rfl

theorem code_1090 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1090]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2026], srcs := [PTX.Opnd.reg 2020, PTX.Opnd.imm 2, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 66) rfl

theorem code_1091 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1091]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7686],
          srcs := [PTX.Opnd.reg 2025, PTX.Opnd.reg 2026] } } :=
  codeSlice_at shardCode_ok (i := 67) rfl

theorem code_1092 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1092]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7687], srcs := [PTX.Opnd.reg 7686, PTX.Opnd.reg 7666] } } :=
  codeSlice_at shardCode_ok (i := 68) rfl

theorem code_1093 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1093]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1133],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 179] } } :=
  codeSlice_at shardCode_ok (i := 69) rfl

theorem code_1094 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1094]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2003 10240 7687 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1133))
        none } :=
  codeSlice_at shardCode_ok (i := 70) rfl

theorem code_1095 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1095]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2003 26624 7687 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1133))
        none } :=
  codeSlice_at shardCode_ok (i := 71) rfl

theorem code_1096 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1096]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 180], srcs := [PTX.Opnd.reg 1997, PTX.Opnd.imm 88] } } :=
  codeSlice_at shardCode_ok (i := 72) rfl

theorem code_1097 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1097]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2027], srcs := [PTX.Opnd.reg 2019, PTX.Opnd.imm 3, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 73) rfl

theorem code_1098 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1098]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2028], srcs := [PTX.Opnd.reg 2020, PTX.Opnd.imm 3, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 74) rfl

theorem code_1099 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1099]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7688],
          srcs := [PTX.Opnd.reg 2027, PTX.Opnd.reg 2028] } } :=
  codeSlice_at shardCode_ok (i := 75) rfl

theorem code_1100 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1100]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7689], srcs := [PTX.Opnd.reg 7688, PTX.Opnd.reg 7666] } } :=
  codeSlice_at shardCode_ok (i := 76) rfl

theorem code_1101 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1101]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1134],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 180] } } :=
  codeSlice_at shardCode_ok (i := 77) rfl

theorem code_1102 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1102]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2006 10240 7689 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1134))
        none } :=
  codeSlice_at shardCode_ok (i := 78) rfl

theorem code_1103 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1103]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2006 26624 7689 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1134))
        none } :=
  codeSlice_at shardCode_ok (i := 79) rfl

theorem code_1104 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1104]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 181], srcs := [PTX.Opnd.reg 1997, PTX.Opnd.imm 96] } } :=
  codeSlice_at shardCode_ok (i := 80) rfl

theorem code_1105 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1105]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2029], srcs := [PTX.Opnd.reg 2019, PTX.Opnd.imm 4, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 81) rfl

theorem code_1106 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1106]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2030], srcs := [PTX.Opnd.reg 2020, PTX.Opnd.imm 4, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 82) rfl

theorem code_1107 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1107]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7690],
          srcs := [PTX.Opnd.reg 2029, PTX.Opnd.reg 2030] } } :=
  codeSlice_at shardCode_ok (i := 83) rfl

theorem code_1108 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1108]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7691], srcs := [PTX.Opnd.reg 7690, PTX.Opnd.reg 7666] } } :=
  codeSlice_at shardCode_ok (i := 84) rfl

theorem code_1109 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1109]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1135],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 181] } } :=
  codeSlice_at shardCode_ok (i := 85) rfl

theorem code_1110 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1110]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2003 12288 7691 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1135))
        none } :=
  codeSlice_at shardCode_ok (i := 86) rfl

theorem code_1111 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1111]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2003 28672 7691 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1135))
        none } :=
  codeSlice_at shardCode_ok (i := 87) rfl

theorem code_1112 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1112]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 182],
          srcs := [PTX.Opnd.reg 1997, PTX.Opnd.imm 104] } } :=
  codeSlice_at shardCode_ok (i := 88) rfl

theorem code_1113 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1113]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2031], srcs := [PTX.Opnd.reg 2019, PTX.Opnd.imm 5, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 89) rfl

theorem code_1114 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1114]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2032], srcs := [PTX.Opnd.reg 2020, PTX.Opnd.imm 5, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 90) rfl

theorem code_1115 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1115]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7692],
          srcs := [PTX.Opnd.reg 2031, PTX.Opnd.reg 2032] } } :=
  codeSlice_at shardCode_ok (i := 91) rfl

theorem code_1116 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1116]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7693], srcs := [PTX.Opnd.reg 7692, PTX.Opnd.reg 7666] } } :=
  codeSlice_at shardCode_ok (i := 92) rfl

theorem code_1117 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1117]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1136],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 182] } } :=
  codeSlice_at shardCode_ok (i := 93) rfl

theorem code_1118 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1118]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2006 12288 7693 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1136))
        none } :=
  codeSlice_at shardCode_ok (i := 94) rfl

theorem code_1119 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1119]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2006 28672 7693 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1136))
        none } :=
  codeSlice_at shardCode_ok (i := 95) rfl

theorem code_1120 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1120]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 183],
          srcs := [PTX.Opnd.reg 1997, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 96) rfl

theorem code_1121 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1121]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2033], srcs := [PTX.Opnd.reg 2019, PTX.Opnd.imm 6, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 97) rfl

theorem code_1122 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1122]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2034], srcs := [PTX.Opnd.reg 2020, PTX.Opnd.imm 6, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 98) rfl

theorem code_1123 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1123]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7694],
          srcs := [PTX.Opnd.reg 2033, PTX.Opnd.reg 2034] } } :=
  codeSlice_at shardCode_ok (i := 99) rfl

theorem code_1124 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1124]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7695], srcs := [PTX.Opnd.reg 7694, PTX.Opnd.reg 7666] } } :=
  codeSlice_at shardCode_ok (i := 100) rfl

theorem code_1125 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1125]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1137],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 183] } } :=
  codeSlice_at shardCode_ok (i := 101) rfl

theorem code_1126 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1126]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2003 14336 7695 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1137))
        none } :=
  codeSlice_at shardCode_ok (i := 102) rfl

theorem code_1127 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1127]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2003 30720 7695 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1137))
        none } :=
  codeSlice_at shardCode_ok (i := 103) rfl

theorem code_1128 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1128]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 184],
          srcs := [PTX.Opnd.reg 1997, PTX.Opnd.imm 120] } } :=
  codeSlice_at shardCode_ok (i := 104) rfl

theorem code_1129 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1129]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2035], srcs := [PTX.Opnd.reg 2019, PTX.Opnd.imm 7, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 105) rfl

theorem code_1130 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1130]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2036], srcs := [PTX.Opnd.reg 2020, PTX.Opnd.imm 7, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 106) rfl

theorem code_1131 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1131]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7696],
          srcs := [PTX.Opnd.reg 2035, PTX.Opnd.reg 2036] } } :=
  codeSlice_at shardCode_ok (i := 107) rfl

theorem code_1132 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1132]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7697], srcs := [PTX.Opnd.reg 7696, PTX.Opnd.reg 7666] } } :=
  codeSlice_at shardCode_ok (i := 108) rfl

theorem code_1133 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1133]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1138],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 184] } } :=
  codeSlice_at shardCode_ok (i := 109) rfl

theorem code_1134 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1134]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2006 14336 7697 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1138))
        none } :=
  codeSlice_at shardCode_ok (i := 110) rfl

theorem code_1135 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1135]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2006 30720 7697 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1138))
        none } :=
  codeSlice_at shardCode_ok (i := 111) rfl

theorem code_1136 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1136]? = some
    { guard := none, op := PTX.Op.cpAsyncCommit } :=
  codeSlice_at shardCode_ok (i := 112) rfl

theorem code_1137 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1137]? = some
    { guard := none, op := PTX.Op.cpAsyncArrive true 1122 32 false } :=
  codeSlice_at shardCode_ok (i := 113) rfl

theorem code_1138 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1138]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2037], srcs := [PTX.Opnd.reg 7179, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 114) rfl

theorem code_1139 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1139]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 185], srcs := [PTX.Opnd.reg 2037, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 115) rfl

theorem code_1140 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1140]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1139],
          srcs := [PTX.Opnd.imm 0, PTX.Opnd.reg 2037, PTX.Opnd.reg 185] } } :=
  codeSlice_at shardCode_ok (i := 116) rfl

theorem code_1141 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1141]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2038],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 185] } } :=
  codeSlice_at shardCode_ok (i := 117) rfl

theorem code_1142 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1142]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2064], srcs := [PTX.Opnd.reg 7180, PTX.Opnd.reg 2038] } } :=
  codeSlice_at shardCode_ok (i := 118) rfl

theorem code_1143 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1143]? = some
    { guard := some (123, false), op := PTX.Op.bra 1203 false } :=
  codeSlice_at shardCode_ok (i := 119) rfl

theorem code_1144 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1144]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1140], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 320] } } :=
  codeSlice_at shardCode_ok (i := 120) rfl

theorem code_1145 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1145]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2039], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 336] } } :=
  codeSlice_at shardCode_ok (i := 121) rfl

theorem code_1146 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1146]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9613 2039 0 (PTX.Opnd.reg 7177) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 122) rfl

theorem code_1147 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1147]? = some
    { guard := some (9613, false), op := PTX.Op.bra 1149 true } :=
  codeSlice_at shardCode_ok (i := 123) rfl

theorem code_1148 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1148]? = some
    { guard := none, op := PTX.Op.bra 1146 true } :=
  codeSlice_at shardCode_ok (i := 124) rfl

theorem code_1149 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1149]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 2040, some 186], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 125) rfl

theorem code_1150 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1150]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 187],
          srcs := [PTX.Opnd.reg 186] } } :=
  codeSlice_at shardCode_ok (i := 126) rfl

theorem code_1151 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1151]? = some
    { guard := some (187, false), op := PTX.Op.bra 1154 false } :=
  codeSlice_at shardCode_ok (i := 127) rfl

theorem code_1152 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1152]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2041],
          srcs := [PTX.Opnd.imm 32768] } } :=
  codeSlice_at shardCode_ok (i := 128) rfl

theorem code_1153 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1153]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 1140 0 (PTX.Opnd.reg 2041) (PTX.Opnd.imm 1) false true
        (PTX.MbarScope.cta) (some 7698) } :=
  codeSlice_at shardCode_ok (i := 129) rfl

theorem code_1154 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1154]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 2042, some 188], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 130) rfl

theorem code_1155 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1155]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 189],
          srcs := [PTX.Opnd.reg 188] } } :=
  codeSlice_at shardCode_ok (i := 131) rfl

theorem code_1156 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1156]? = some
    { guard := some (189, false), op := PTX.Op.bra 1164 false } :=
  codeSlice_at shardCode_ok (i := 132) rfl

theorem code_1157 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1157]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2043], srcs := [PTX.Opnd.reg 1090, PTX.Opnd.reg 7174] } } :=
  codeSlice_at shardCode_ok (i := 133) rfl

theorem code_1158 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1158]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2044], srcs := [PTX.Opnd.reg 1117, PTX.Opnd.reg 2043] } } :=
  codeSlice_at shardCode_ok (i := 134) rfl

theorem code_1159 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1159]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2045], srcs := [PTX.Opnd.reg 2044, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 135) rfl

theorem code_1160 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1160]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2046], srcs := [PTX.Opnd.reg 2045, PTX.Opnd.imm 1024] } } :=
  codeSlice_at shardCode_ok (i := 136) rfl

theorem code_1161 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1161]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 7699 (PTX.Opnd.reg 7289)) } :=
  codeSlice_at shardCode_ok (i := 137) rfl

theorem code_1162 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1162]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7700],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 138) rfl

theorem code_1163 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1163]? = some
    { guard := none,
      op := PTX.Op.cpTensor false false 2535 166912 (PTX.Opnd.reg 7699) [PTX.Opnd.reg 2046,
          PTX.Opnd.reg 1087, PTX.Opnd.reg 7169] 1140 0 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 7700)) } :=
  codeSlice_at shardCode_ok (i := 139) rfl

theorem code_1164 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1164]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 2047, some 190], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 140) rfl

theorem code_1165 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1165]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 191],
          srcs := [PTX.Opnd.reg 190] } } :=
  codeSlice_at shardCode_ok (i := 141) rfl

theorem code_1166 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1166]? = some
    { guard := some (191, false), op := PTX.Op.bra 1174 false } :=
  codeSlice_at shardCode_ok (i := 142) rfl

theorem code_1167 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1167]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2048], srcs := [PTX.Opnd.reg 1090, PTX.Opnd.reg 7174] } } :=
  codeSlice_at shardCode_ok (i := 143) rfl

theorem code_1168 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1168]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2049], srcs := [PTX.Opnd.reg 1117, PTX.Opnd.reg 2048] } } :=
  codeSlice_at shardCode_ok (i := 144) rfl

theorem code_1169 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1169]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2050], srcs := [PTX.Opnd.reg 2049, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 145) rfl

theorem code_1170 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1170]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2051], srcs := [PTX.Opnd.reg 2050, PTX.Opnd.imm 1088] } } :=
  codeSlice_at shardCode_ok (i := 146) rfl

theorem code_1171 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1171]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 7701 (PTX.Opnd.reg 7289)) } :=
  codeSlice_at shardCode_ok (i := 147) rfl

theorem code_1172 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1172]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7702],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 148) rfl

theorem code_1173 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1173]? = some
    { guard := none,
      op := PTX.Op.cpTensor false false 2535 183296 (PTX.Opnd.reg 7701) [PTX.Opnd.reg 2051,
          PTX.Opnd.reg 1087, PTX.Opnd.reg 7169] 1140 0 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 7702)) } :=
  codeSlice_at shardCode_ok (i := 149) rfl

theorem code_1174 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1174]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2052], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 344] } } :=
  codeSlice_at shardCode_ok (i := 150) rfl

theorem code_1175 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1175]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9614 2052 0 (PTX.Opnd.reg 7178) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 151) rfl

theorem code_1176 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1176]? = some
    { guard := some (9614, false), op := PTX.Op.bra 1178 true } :=
  codeSlice_at shardCode_ok (i := 152) rfl

theorem code_1177 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1177]? = some
    { guard := none, op := PTX.Op.bra 1175 true } :=
  codeSlice_at shardCode_ok (i := 153) rfl

theorem code_1178 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1178]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 2053, some 192], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 154) rfl

theorem code_1179 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1179]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 193],
          srcs := [PTX.Opnd.reg 192] } } :=
  codeSlice_at shardCode_ok (i := 155) rfl

theorem code_1180 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1180]? = some
    { guard := some (193, false), op := PTX.Op.bra 1183 false } :=
  codeSlice_at shardCode_ok (i := 156) rfl

theorem code_1181 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1181]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2054],
          srcs := [PTX.Opnd.imm 32768] } } :=
  codeSlice_at shardCode_ok (i := 157) rfl

theorem code_1182 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1182]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 2535 328 (PTX.Opnd.reg 2054) (PTX.Opnd.imm 1) false true
        (PTX.MbarScope.cta) (some 7703) } :=
  codeSlice_at shardCode_ok (i := 158) rfl

theorem code_1183 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1183]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 2055, some 194], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 159) rfl

theorem code_1184 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1184]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 195],
          srcs := [PTX.Opnd.reg 194] } } :=
  codeSlice_at shardCode_ok (i := 160) rfl

theorem code_1185 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1185]? = some
    { guard := some (195, false), op := PTX.Op.bra 1192 false } :=
  codeSlice_at shardCode_ok (i := 161) rfl

theorem code_1186 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1186]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2056], srcs := [PTX.Opnd.reg 7174, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 162) rfl

theorem code_1187 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1187]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2057], srcs := [PTX.Opnd.imm 1024, PTX.Opnd.reg 2056] } } :=
  codeSlice_at shardCode_ok (i := 163) rfl

theorem code_1188 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1188]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 7704 (PTX.Opnd.reg 7289)) } :=
  codeSlice_at shardCode_ok (i := 164) rfl

theorem code_1189 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1189]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2058], srcs := [PTX.Opnd.reg 1087, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 165) rfl

theorem code_1190 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1190]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7705],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 166) rfl

theorem code_1191 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1191]? = some
    { guard := none,
      op := PTX.Op.cpTensor false false 2535 199680 (PTX.Opnd.reg 7704) [PTX.Opnd.reg 2057,
          PTX.Opnd.reg 2058, PTX.Opnd.reg 7169] 2535 328 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 7705)) } :=
  codeSlice_at shardCode_ok (i := 167) rfl

theorem code_1192 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1192]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 2059, some 196], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 168) rfl

theorem code_1193 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1193]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 197],
          srcs := [PTX.Opnd.reg 196] } } :=
  codeSlice_at shardCode_ok (i := 169) rfl

theorem code_1194 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1194]? = some
    { guard := some (197, false), op := PTX.Op.bra 1201 false } :=
  codeSlice_at shardCode_ok (i := 170) rfl

theorem code_1195 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1195]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2060], srcs := [PTX.Opnd.reg 7174, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 171) rfl

theorem code_1196 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1196]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2061], srcs := [PTX.Opnd.imm 1088, PTX.Opnd.reg 2060] } } :=
  codeSlice_at shardCode_ok (i := 172) rfl

theorem code_1197 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1197]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 7706 (PTX.Opnd.reg 7289)) } :=
  codeSlice_at shardCode_ok (i := 173) rfl

theorem code_1198 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1198]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2062], srcs := [PTX.Opnd.reg 1087, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 174) rfl

theorem code_1199 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1199]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7707],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 175) rfl

theorem code_1200 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1200]? = some
    { guard := none,
      op := PTX.Op.cpTensor false false 2535 216064 (PTX.Opnd.reg 7706) [PTX.Opnd.reg 2061,
          PTX.Opnd.reg 2062, PTX.Opnd.reg 7169] 2535 328 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 7707)) } :=
  codeSlice_at shardCode_ok (i := 176) rfl

theorem code_1201 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1201]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7178], srcs := [PTX.Opnd.reg 7178, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 177) rfl

theorem code_1202 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1202]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7177], srcs := [PTX.Opnd.reg 7177, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 178) rfl

theorem code_1203 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1203]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2065], srcs := [PTX.Opnd.reg 1139, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 179) rfl

theorem code_1204 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1204]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1141], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 2065] } } :=
  codeSlice_at shardCode_ok (i := 180) rfl

theorem code_1205 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1205]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2063], srcs := [PTX.Opnd.reg 1141, PTX.Opnd.imm 56] } } :=
  codeSlice_at shardCode_ok (i := 181) rfl

theorem code_1206 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1206]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9615 2063 0 (PTX.Opnd.reg 2064) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 182) rfl

theorem code_1207 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1207]? = some
    { guard := some (9615, false), op := PTX.Op.bra 1209 true } :=
  codeSlice_at shardCode_ok (i := 183) rfl

theorem code_1208 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1208]? = some
    { guard := none, op := PTX.Op.bra 1206 true } :=
  codeSlice_at shardCode_ok (i := 184) rfl

theorem code_1209 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1209]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9538],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 185) rfl

theorem code_1210 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1210]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 777],
          srcs := [PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 186) rfl

theorem code_1211 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1211]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 10],
          srcs := [PTX.Opnd.reg 777] } } :=
  codeSlice_at shardCode_ok (i := 187) rfl

theorem code_1212 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1212]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7708], srcs := [PTX.Opnd.reg 9538, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 188) rfl

theorem code_1213 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1213]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7709], srcs := [PTX.Opnd.reg 7295, PTX.Opnd.reg 7708] } } :=
  codeSlice_at shardCode_ok (i := 189) rfl

theorem code_1214 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1214]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.s) 32, vec := 1,
          ext := PTX.MemExt.sign 64, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7709 64, off := 0 }, dsts := [some 7710], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 190) rfl

theorem code_1215 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1215]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7711], srcs := [PTX.Opnd.reg 7294, PTX.Opnd.reg 7708] } } :=
  codeSlice_at shardCode_ok (i := 191) rfl

theorem code_1216 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1216]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.s) 32, vec := 1,
          ext := PTX.MemExt.sign 64, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7711 64, off := 0 }, dsts := [some 7712], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 192) rfl

theorem code_1217 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1217]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7713], srcs := [PTX.Opnd.reg 7499, PTX.Opnd.reg 7710] } } :=
  codeSlice_at shardCode_ok (i := 193) rfl

theorem code_1218 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1218]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7714],
          srcs := [PTX.Opnd.reg 7497, PTX.Opnd.reg 7712, PTX.Opnd.reg 7713] } } :=
  codeSlice_at shardCode_ok (i := 194) rfl

theorem code_1219 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1219]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7715], srcs := [PTX.Opnd.reg 7714, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 195) rfl

theorem code_1220 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1220]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7716], srcs := [PTX.Opnd.reg 7301, PTX.Opnd.reg 7715] } } :=
  codeSlice_at shardCode_ok (i := 196) rfl

theorem code_1221 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1221]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7717], srcs := [PTX.Opnd.reg 9538, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 197) rfl

theorem code_1222 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1222]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7718], srcs := [PTX.Opnd.reg 7292, PTX.Opnd.reg 7717] } } :=
  codeSlice_at shardCode_ok (i := 198) rfl

theorem code_1223 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1223]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7718 64, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 7716], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 199) rfl

theorem code_1224 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1224]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9538],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 200) rfl

theorem code_1225 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1225]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 777],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 201) rfl

theorem code_1226 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1226]? = some
    { guard := some (10, false), op := PTX.Op.bra 1211 false } :=
  codeSlice_at shardCode_ok (i := 202) rfl

theorem code_1227 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1227]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2066], srcs := [PTX.Opnd.reg 1061, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 203) rfl

theorem code_1228 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1228]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2067], srcs := [PTX.Opnd.reg 2066, PTX.Opnd.imm 1008] } } :=
  codeSlice_at shardCode_ok (i := 204) rfl

theorem code_1229 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1229]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2068], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 2067] } } :=
  codeSlice_at shardCode_ok (i := 205) rfl

theorem code_1230 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1230]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2069], srcs := [PTX.Opnd.reg 2068, PTX.Opnd.imm 69632] } } :=
  codeSlice_at shardCode_ok (i := 206) rfl

theorem code_1231 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1231]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 2070], srcs := [PTX.Opnd.reg 2069, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 207) rfl

theorem code_1232 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1232]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2071], srcs := [PTX.Opnd.reg 2070, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 208) rfl

theorem code_1233 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1233]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2072], srcs := [PTX.Opnd.reg 2071, PTX.Opnd.reg 2069] } } :=
  codeSlice_at shardCode_ok (i := 209) rfl

theorem code_1234 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1234]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2073], srcs := [PTX.Opnd.reg 2068, PTX.Opnd.imm 68608] } } :=
  codeSlice_at shardCode_ok (i := 210) rfl

theorem code_1235 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1235]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 2074], srcs := [PTX.Opnd.reg 2073, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 211) rfl

theorem code_1236 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1236]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2075], srcs := [PTX.Opnd.reg 2074, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 212) rfl

theorem code_1237 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1237]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2076], srcs := [PTX.Opnd.reg 2075, PTX.Opnd.reg 2073] } } :=
  codeSlice_at shardCode_ok (i := 213) rfl

theorem code_1238 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1238]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 2, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7292 64, off := 0 }, dsts := [some 2077, some 2078],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 214) rfl

theorem code_1239 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1239]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2079], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 0, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 215) rfl

theorem code_1240 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1240]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2080], srcs := [PTX.Opnd.reg 2078, PTX.Opnd.imm 0, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 216) rfl

theorem code_1241 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1241]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7719],
          srcs := [PTX.Opnd.reg 2079, PTX.Opnd.reg 2080] } } :=
  codeSlice_at shardCode_ok (i := 217) rfl

theorem code_1242 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1242]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 64, src := PTX.DType.int (PTX.IType.u) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 7720, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 2066] } } :=
  codeSlice_at shardCode_ok (i := 218) rfl

theorem code_1243 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1243]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7721], srcs := [PTX.Opnd.reg 7720, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 219) rfl

theorem code_1244 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1244]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7722], srcs := [PTX.Opnd.reg 7719, PTX.Opnd.reg 7721] } } :=
  codeSlice_at shardCode_ok (i := 220) rfl

theorem code_1245 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1245]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2081], srcs := [PTX.Opnd.reg 1139, PTX.Opnd.imm 15] } } :=
  codeSlice_at shardCode_ok (i := 221) rfl

theorem code_1246 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1246]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2082], srcs := [PTX.Opnd.reg 2076, PTX.Opnd.reg 2081] } } :=
  codeSlice_at shardCode_ok (i := 222) rfl

theorem code_1247 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1247]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2082 0 7722 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1123))
        none } :=
  codeSlice_at shardCode_ok (i := 223) rfl

theorem code_1248 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1248]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2082 16384 7722 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1123))
        none } :=
  codeSlice_at shardCode_ok (i := 224) rfl

theorem code_1249 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1249]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2083], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 1, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 225) rfl

theorem code_1250 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1250]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2084], srcs := [PTX.Opnd.reg 2078, PTX.Opnd.imm 1, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 226) rfl

theorem code_1251 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1251]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7723],
          srcs := [PTX.Opnd.reg 2083, PTX.Opnd.reg 2084] } } :=
  codeSlice_at shardCode_ok (i := 227) rfl

theorem code_1252 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1252]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7724], srcs := [PTX.Opnd.reg 7723, PTX.Opnd.reg 7721] } } :=
  codeSlice_at shardCode_ok (i := 228) rfl

theorem code_1253 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1253]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2085], srcs := [PTX.Opnd.reg 2072, PTX.Opnd.reg 2081] } } :=
  codeSlice_at shardCode_ok (i := 229) rfl

theorem code_1254 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1254]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2085 0 7724 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1124))
        none } :=
  codeSlice_at shardCode_ok (i := 230) rfl

theorem code_1255 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1255]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2085 16384 7724 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1124))
        none } :=
  codeSlice_at shardCode_ok (i := 231) rfl

theorem code_1256 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1256]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2086], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 2, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 232) rfl

theorem code_1257 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1257]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2087], srcs := [PTX.Opnd.reg 2078, PTX.Opnd.imm 2, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 233) rfl

theorem code_1258 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1258]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7725],
          srcs := [PTX.Opnd.reg 2086, PTX.Opnd.reg 2087] } } :=
  codeSlice_at shardCode_ok (i := 234) rfl

theorem code_1259 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1259]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7726], srcs := [PTX.Opnd.reg 7725, PTX.Opnd.reg 7721] } } :=
  codeSlice_at shardCode_ok (i := 235) rfl

theorem code_1260 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1260]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2082 2048 7726 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1125))
        none } :=
  codeSlice_at shardCode_ok (i := 236) rfl

theorem code_1261 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1261]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2082 18432 7726 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1125))
        none } :=
  codeSlice_at shardCode_ok (i := 237) rfl

theorem code_1262 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1262]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2088], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 3, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 238) rfl

theorem code_1263 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1263]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2089], srcs := [PTX.Opnd.reg 2078, PTX.Opnd.imm 3, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 239) rfl

theorem code_1264 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1264]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7727],
          srcs := [PTX.Opnd.reg 2088, PTX.Opnd.reg 2089] } } :=
  codeSlice_at shardCode_ok (i := 240) rfl

theorem code_1265 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1265]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7728], srcs := [PTX.Opnd.reg 7727, PTX.Opnd.reg 7721] } } :=
  codeSlice_at shardCode_ok (i := 241) rfl

theorem code_1266 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1266]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2085 2048 7728 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1126))
        none } :=
  codeSlice_at shardCode_ok (i := 242) rfl

theorem code_1267 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1267]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2085 18432 7728 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1126))
        none } :=
  codeSlice_at shardCode_ok (i := 243) rfl

theorem code_1268 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1268]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2090], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 4, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 244) rfl

theorem code_1269 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1269]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2091], srcs := [PTX.Opnd.reg 2078, PTX.Opnd.imm 4, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 245) rfl

theorem code_1270 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1270]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7729],
          srcs := [PTX.Opnd.reg 2090, PTX.Opnd.reg 2091] } } :=
  codeSlice_at shardCode_ok (i := 246) rfl

theorem code_1271 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1271]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7730], srcs := [PTX.Opnd.reg 7729, PTX.Opnd.reg 7721] } } :=
  codeSlice_at shardCode_ok (i := 247) rfl

theorem code_1272 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1272]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2082 4096 7730 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1127))
        none } :=
  codeSlice_at shardCode_ok (i := 248) rfl

theorem code_1273 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1273]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2082 20480 7730 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1127))
        none } :=
  codeSlice_at shardCode_ok (i := 249) rfl

theorem code_1274 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1274]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2092], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 5, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 250) rfl

theorem code_1275 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1275]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2093], srcs := [PTX.Opnd.reg 2078, PTX.Opnd.imm 5, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 251) rfl

theorem code_1276 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1276]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7731],
          srcs := [PTX.Opnd.reg 2092, PTX.Opnd.reg 2093] } } :=
  codeSlice_at shardCode_ok (i := 252) rfl

theorem code_1277 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1277]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7732], srcs := [PTX.Opnd.reg 7731, PTX.Opnd.reg 7721] } } :=
  codeSlice_at shardCode_ok (i := 253) rfl

theorem code_1278 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1278]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2085 4096 7732 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1128))
        none } :=
  codeSlice_at shardCode_ok (i := 254) rfl

theorem code_1279 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1279]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2085 20480 7732 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1128))
        none } :=
  codeSlice_at shardCode_ok (i := 255) rfl

theorem code_1280 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1280]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2094], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 6, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 256) rfl

theorem code_1281 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1281]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2095], srcs := [PTX.Opnd.reg 2078, PTX.Opnd.imm 6, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 257) rfl

theorem code_1282 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1282]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7733],
          srcs := [PTX.Opnd.reg 2094, PTX.Opnd.reg 2095] } } :=
  codeSlice_at shardCode_ok (i := 258) rfl

theorem code_1283 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1283]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7734], srcs := [PTX.Opnd.reg 7733, PTX.Opnd.reg 7721] } } :=
  codeSlice_at shardCode_ok (i := 259) rfl

theorem code_1284 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1284]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2082 6144 7734 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1129))
        none } :=
  codeSlice_at shardCode_ok (i := 260) rfl

theorem code_1285 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1285]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2082 22528 7734 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1129))
        none } :=
  codeSlice_at shardCode_ok (i := 261) rfl

theorem code_1286 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1286]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2096], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 7, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 262) rfl

theorem code_1287 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1287]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2097], srcs := [PTX.Opnd.reg 2078, PTX.Opnd.imm 7, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 263) rfl

theorem code_1288 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1288]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7735],
          srcs := [PTX.Opnd.reg 2096, PTX.Opnd.reg 2097] } } :=
  codeSlice_at shardCode_ok (i := 264) rfl

theorem code_1289 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1289]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7736], srcs := [PTX.Opnd.reg 7735, PTX.Opnd.reg 7721] } } :=
  codeSlice_at shardCode_ok (i := 265) rfl

theorem code_1290 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1290]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2085 6144 7736 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1130))
        none } :=
  codeSlice_at shardCode_ok (i := 266) rfl

theorem code_1291 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1291]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2085 22528 7736 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1130))
        none } :=
  codeSlice_at shardCode_ok (i := 267) rfl

theorem code_1292 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1292]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 2, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7292 64, off := 8 }, dsts := [some 2098, some 2099],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 268) rfl

theorem code_1293 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1293]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2100], srcs := [PTX.Opnd.reg 2098, PTX.Opnd.imm 0, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 269) rfl

theorem code_1294 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1294]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2101], srcs := [PTX.Opnd.reg 2099, PTX.Opnd.imm 0, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 270) rfl

theorem code_1295 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1295]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7737],
          srcs := [PTX.Opnd.reg 2100, PTX.Opnd.reg 2101] } } :=
  codeSlice_at shardCode_ok (i := 271) rfl

theorem code_1296 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1296]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7738], srcs := [PTX.Opnd.reg 7737, PTX.Opnd.reg 7721] } } :=
  codeSlice_at shardCode_ok (i := 272) rfl

theorem code_1297 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1297]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2082 8192 7738 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1131))
        none } :=
  codeSlice_at shardCode_ok (i := 273) rfl

theorem code_1298 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1298]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2082 24576 7738 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1131))
        none } :=
  codeSlice_at shardCode_ok (i := 274) rfl

theorem code_1299 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1299]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2102], srcs := [PTX.Opnd.reg 2098, PTX.Opnd.imm 1, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 275) rfl

theorem code_1300 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1300]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2103], srcs := [PTX.Opnd.reg 2099, PTX.Opnd.imm 1, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 276) rfl

theorem code_1301 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1301]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7739],
          srcs := [PTX.Opnd.reg 2102, PTX.Opnd.reg 2103] } } :=
  codeSlice_at shardCode_ok (i := 277) rfl

theorem code_1302 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1302]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7740], srcs := [PTX.Opnd.reg 7739, PTX.Opnd.reg 7721] } } :=
  codeSlice_at shardCode_ok (i := 278) rfl

theorem code_1303 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1303]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2085 8192 7740 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1132))
        none } :=
  codeSlice_at shardCode_ok (i := 279) rfl

theorem code_1304 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1304]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2085 24576 7740 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1132))
        none } :=
  codeSlice_at shardCode_ok (i := 280) rfl

theorem code_1305 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1305]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2104], srcs := [PTX.Opnd.reg 2098, PTX.Opnd.imm 2, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 281) rfl

theorem code_1306 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1306]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2105], srcs := [PTX.Opnd.reg 2099, PTX.Opnd.imm 2, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 282) rfl

theorem code_1307 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1307]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7741],
          srcs := [PTX.Opnd.reg 2104, PTX.Opnd.reg 2105] } } :=
  codeSlice_at shardCode_ok (i := 283) rfl

theorem code_1308 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1308]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7742], srcs := [PTX.Opnd.reg 7741, PTX.Opnd.reg 7721] } } :=
  codeSlice_at shardCode_ok (i := 284) rfl

theorem code_1309 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1309]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2082 10240 7742 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1133))
        none } :=
  codeSlice_at shardCode_ok (i := 285) rfl

theorem code_1310 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1310]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2082 26624 7742 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1133))
        none } :=
  codeSlice_at shardCode_ok (i := 286) rfl

theorem code_1311 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1311]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2106], srcs := [PTX.Opnd.reg 2098, PTX.Opnd.imm 3, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 287) rfl

theorem code_1312 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1312]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2107], srcs := [PTX.Opnd.reg 2099, PTX.Opnd.imm 3, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 288) rfl

theorem code_1313 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1313]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7743],
          srcs := [PTX.Opnd.reg 2106, PTX.Opnd.reg 2107] } } :=
  codeSlice_at shardCode_ok (i := 289) rfl

theorem code_1314 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1314]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7744], srcs := [PTX.Opnd.reg 7743, PTX.Opnd.reg 7721] } } :=
  codeSlice_at shardCode_ok (i := 290) rfl

theorem code_1315 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1315]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2085 10240 7744 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1134))
        none } :=
  codeSlice_at shardCode_ok (i := 291) rfl

theorem code_1316 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1316]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2085 26624 7744 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1134))
        none } :=
  codeSlice_at shardCode_ok (i := 292) rfl

theorem code_1317 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1317]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2108], srcs := [PTX.Opnd.reg 2098, PTX.Opnd.imm 4, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 293) rfl

theorem code_1318 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1318]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2109], srcs := [PTX.Opnd.reg 2099, PTX.Opnd.imm 4, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 294) rfl

theorem code_1319 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1319]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7745],
          srcs := [PTX.Opnd.reg 2108, PTX.Opnd.reg 2109] } } :=
  codeSlice_at shardCode_ok (i := 295) rfl

theorem code_1320 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1320]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7746], srcs := [PTX.Opnd.reg 7745, PTX.Opnd.reg 7721] } } :=
  codeSlice_at shardCode_ok (i := 296) rfl

theorem code_1321 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1321]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2082 12288 7746 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1135))
        none } :=
  codeSlice_at shardCode_ok (i := 297) rfl

theorem code_1322 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1322]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2082 28672 7746 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1135))
        none } :=
  codeSlice_at shardCode_ok (i := 298) rfl

theorem code_1323 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1323]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2110], srcs := [PTX.Opnd.reg 2098, PTX.Opnd.imm 5, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 299) rfl

theorem code_1324 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1324]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2111], srcs := [PTX.Opnd.reg 2099, PTX.Opnd.imm 5, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 300) rfl

theorem code_1325 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1325]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7747],
          srcs := [PTX.Opnd.reg 2110, PTX.Opnd.reg 2111] } } :=
  codeSlice_at shardCode_ok (i := 301) rfl

theorem code_1326 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1326]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7748], srcs := [PTX.Opnd.reg 7747, PTX.Opnd.reg 7721] } } :=
  codeSlice_at shardCode_ok (i := 302) rfl

theorem code_1327 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1327]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2085 12288 7748 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1136))
        none } :=
  codeSlice_at shardCode_ok (i := 303) rfl

theorem code_1328 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1328]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2085 28672 7748 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1136))
        none } :=
  codeSlice_at shardCode_ok (i := 304) rfl

theorem code_1329 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1329]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2112], srcs := [PTX.Opnd.reg 2098, PTX.Opnd.imm 6, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 305) rfl

theorem code_1330 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1330]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2113], srcs := [PTX.Opnd.reg 2099, PTX.Opnd.imm 6, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 306) rfl

theorem code_1331 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1331]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7749],
          srcs := [PTX.Opnd.reg 2112, PTX.Opnd.reg 2113] } } :=
  codeSlice_at shardCode_ok (i := 307) rfl

theorem code_1332 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1332]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7750], srcs := [PTX.Opnd.reg 7749, PTX.Opnd.reg 7721] } } :=
  codeSlice_at shardCode_ok (i := 308) rfl

theorem code_1333 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1333]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2082 14336 7750 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1137))
        none } :=
  codeSlice_at shardCode_ok (i := 309) rfl

theorem code_1334 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1334]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2082 30720 7750 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1137))
        none } :=
  codeSlice_at shardCode_ok (i := 310) rfl

theorem code_1335 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1335]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2114], srcs := [PTX.Opnd.reg 2098, PTX.Opnd.imm 7, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 311) rfl

theorem code_1336 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1336]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2115], srcs := [PTX.Opnd.reg 2099, PTX.Opnd.imm 7, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 312) rfl

theorem code_1337 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1337]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7751],
          srcs := [PTX.Opnd.reg 2114, PTX.Opnd.reg 2115] } } :=
  codeSlice_at shardCode_ok (i := 313) rfl

theorem code_1338 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1338]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7752], srcs := [PTX.Opnd.reg 7751, PTX.Opnd.reg 7721] } } :=
  codeSlice_at shardCode_ok (i := 314) rfl

theorem code_1339 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1339]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2085 14336 7752 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1138))
        none } :=
  codeSlice_at shardCode_ok (i := 315) rfl

theorem code_1340 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1340]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2085 30720 7752 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1138))
        none } :=
  codeSlice_at shardCode_ok (i := 316) rfl

theorem code_1341 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1341]? = some
    { guard := none, op := PTX.Op.cpAsyncCommit } :=
  codeSlice_at shardCode_ok (i := 317) rfl

theorem code_1342 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1342]? = some
    { guard := none, op := PTX.Op.cpAsyncArrive true 1141 32 false } :=
  codeSlice_at shardCode_ok (i := 318) rfl

theorem code_1343 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1343]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2116], srcs := [PTX.Opnd.reg 1139, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 319) rfl

theorem code_1344 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1344]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 198], srcs := [PTX.Opnd.reg 2116, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 320) rfl

theorem code_1345 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1345]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7179],
          srcs := [PTX.Opnd.imm 0, PTX.Opnd.reg 2116, PTX.Opnd.reg 198] } } :=
  codeSlice_at shardCode_ok (i := 321) rfl

theorem code_1346 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1346]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2117],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 198] } } :=
  codeSlice_at shardCode_ok (i := 322) rfl

theorem code_1347 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1347]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7180], srcs := [PTX.Opnd.reg 2064, PTX.Opnd.reg 2117] } } :=
  codeSlice_at shardCode_ok (i := 323) rfl

theorem code_1348 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1348]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7174], srcs := [PTX.Opnd.reg 7174, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 324) rfl

theorem code_1349 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1349]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.max false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2118], srcs := [PTX.Opnd.reg 1091, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 325) rfl

theorem code_1350 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1350]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.min false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2119], srcs := [PTX.Opnd.reg 2118, PTX.Opnd.imm 9] } } :=
  codeSlice_at shardCode_ok (i := 326) rfl

theorem code_1351 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1351]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 199],
          srcs := [PTX.Opnd.reg 7174, PTX.Opnd.reg 2119] } } :=
  codeSlice_at shardCode_ok (i := 327) rfl

theorem code_1352 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1352]? = some
    { guard := some (199, false), op := PTX.Op.bra 917 false } :=
  codeSlice_at shardCode_ok (i := 328) rfl

theorem code_1353 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1353]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.max false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2120], srcs := [PTX.Opnd.reg 1091, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 329) rfl

theorem code_1354 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1354]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.min false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7181], srcs := [PTX.Opnd.reg 2120, PTX.Opnd.imm 9] } } :=
  codeSlice_at shardCode_ok (i := 330) rfl

theorem code_1355 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1355]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 200], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 14] } } :=
  codeSlice_at shardCode_ok (i := 331) rfl

theorem code_1356 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1356]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 201],
          srcs := [PTX.Opnd.reg 7] } } :=
  codeSlice_at shardCode_ok (i := 332) rfl

theorem code_1357 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1357]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.pred, sat := false, dsts := [some 202],
          srcs := [PTX.Opnd.reg 200, PTX.Opnd.reg 201] } } :=
  codeSlice_at shardCode_ok (i := 333) rfl

theorem code_1358 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1358]? = some
    { guard := some (202, false), op := PTX.Op.bra 1384 false } :=
  codeSlice_at shardCode_ok (i := 334) rfl

theorem code_1359 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1359]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1142], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 320] } } :=
  codeSlice_at shardCode_ok (i := 335) rfl

theorem code_1360 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1360]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2121], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 336] } } :=
  codeSlice_at shardCode_ok (i := 336) rfl

theorem code_1361 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1361]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9616 2121 0 (PTX.Opnd.reg 7177) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 337) rfl

theorem code_1362 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1362]? = some
    { guard := some (9616, false), op := PTX.Op.bra 1364 true } :=
  codeSlice_at shardCode_ok (i := 338) rfl

theorem code_1363 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1363]? = some
    { guard := none, op := PTX.Op.bra 1361 true } :=
  codeSlice_at shardCode_ok (i := 339) rfl

theorem code_1364 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1364]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 2122, some 203], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 340) rfl

theorem code_1365 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1365]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 204],
          srcs := [PTX.Opnd.reg 203] } } :=
  codeSlice_at shardCode_ok (i := 341) rfl

theorem code_1366 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1366]? = some
    { guard := some (204, false), op := PTX.Op.bra 1369 false } :=
  codeSlice_at shardCode_ok (i := 342) rfl

theorem code_1367 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1367]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2123],
          srcs := [PTX.Opnd.imm 32768] } } :=
  codeSlice_at shardCode_ok (i := 343) rfl

theorem code_1368 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1368]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 1142 0 (PTX.Opnd.reg 2123) (PTX.Opnd.imm 1) false true
        (PTX.MbarScope.cta) (some 7753) } :=
  codeSlice_at shardCode_ok (i := 344) rfl

theorem code_1369 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1369]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1143], srcs := [PTX.Opnd.reg 7181, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 345) rfl

theorem code_1370 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1370]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 2124, some 205], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 346) rfl

theorem code_1371 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1371]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 206],
          srcs := [PTX.Opnd.reg 205] } } :=
  codeSlice_at shardCode_ok (i := 347) rfl

theorem code_1372 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1372]? = some
    { guard := some (206, false), op := PTX.Op.bra 1377 false } :=
  codeSlice_at shardCode_ok (i := 348) rfl

theorem code_1373 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1373]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2125], srcs := [PTX.Opnd.imm 1152, PTX.Opnd.reg 1143] } } :=
  codeSlice_at shardCode_ok (i := 349) rfl

theorem code_1374 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1374]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 7754 (PTX.Opnd.reg 7289)) } :=
  codeSlice_at shardCode_ok (i := 350) rfl

theorem code_1375 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1375]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7755],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 351) rfl

theorem code_1376 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1376]? = some
    { guard := none,
      op := PTX.Op.cpTensor false false 2535 166912 (PTX.Opnd.reg 7754) [PTX.Opnd.reg 2125,
          PTX.Opnd.reg 1087, PTX.Opnd.reg 7169] 1142 0 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 7755)) } :=
  codeSlice_at shardCode_ok (i := 352) rfl

theorem code_1377 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1377]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 2126, some 207], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 353) rfl

theorem code_1378 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1378]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 208],
          srcs := [PTX.Opnd.reg 207] } } :=
  codeSlice_at shardCode_ok (i := 354) rfl

theorem code_1379 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1379]? = some
    { guard := some (208, false), op := PTX.Op.bra 1384 false } :=
  codeSlice_at shardCode_ok (i := 355) rfl

theorem code_1380 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1380]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2127], srcs := [PTX.Opnd.imm 1216, PTX.Opnd.reg 1143] } } :=
  codeSlice_at shardCode_ok (i := 356) rfl

theorem code_1381 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1381]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 7756 (PTX.Opnd.reg 7289)) } :=
  codeSlice_at shardCode_ok (i := 357) rfl

theorem code_1382 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1382]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7757],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 358) rfl

theorem code_1383 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1383]? = some
    { guard := none,
      op := PTX.Op.cpTensor false false 2535 183296 (PTX.Opnd.reg 7756) [PTX.Opnd.reg 2127,
          PTX.Opnd.reg 1087, PTX.Opnd.reg 7169] 1142 0 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 7757)) } :=
  codeSlice_at shardCode_ok (i := 359) rfl

theorem code_1384 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1384]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ge) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 209],
          srcs := [PTX.Opnd.reg 7181, PTX.Opnd.reg 1091] } } :=
  codeSlice_at shardCode_ok (i := 360) rfl

theorem code_1385 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1385]? = some
    { guard := some (209, false), op := PTX.Op.bra 1744 false } :=
  codeSlice_at shardCode_ok (i := 361) rfl

theorem code_1386 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1386]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 2128], srcs := [PTX.Opnd.reg 1061, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 362) rfl

theorem code_1387 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1387]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1146], srcs := [PTX.Opnd.reg 2128, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 363) rfl

theorem code_1388 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1388]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2129], srcs := [PTX.Opnd.reg 1061, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 364) rfl

theorem code_1389 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1389]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1147], srcs := [PTX.Opnd.reg 2129, PTX.Opnd.imm 56] } } :=
  codeSlice_at shardCode_ok (i := 365) rfl

theorem code_1390 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1390]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2130], srcs := [PTX.Opnd.reg 1146, PTX.Opnd.reg 1147] } } :=
  codeSlice_at shardCode_ok (i := 366) rfl

theorem code_1391 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1391]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.s) 64, src := PTX.DType.int (PTX.IType.s) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 7760, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 7170] } } :=
  codeSlice_at shardCode_ok (i := 367) rfl

theorem code_1392 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1392]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7761], srcs := [PTX.Opnd.reg 7505, PTX.Opnd.reg 7760] } } :=
  codeSlice_at shardCode_ok (i := 368) rfl

theorem code_1393 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1393]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7762], srcs := [PTX.Opnd.reg 7761, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 369) rfl

theorem code_1394 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1394]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7763], srcs := [PTX.Opnd.reg 7504, PTX.Opnd.reg 7762] } } :=
  codeSlice_at shardCode_ok (i := 370) rfl

theorem code_1395 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1395]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 7781], srcs := [PTX.Opnd.reg 1147, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 371) rfl

theorem code_1396 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1396]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1144], srcs := [PTX.Opnd.reg 1116, PTX.Opnd.reg 7181] } } :=
  codeSlice_at shardCode_ok (i := 372) rfl

theorem code_1397 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1397]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1145], srcs := [PTX.Opnd.reg 1144, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 373) rfl

theorem code_1398 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1398]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1148], srcs := [PTX.Opnd.reg 2130, PTX.Opnd.reg 1145] } } :=
  codeSlice_at shardCode_ok (i := 374) rfl

theorem code_1399 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1399]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7182],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 375) rfl

theorem code_1400 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1400]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 778],
          srcs := [PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 376) rfl

theorem code_1401 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1401]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 11],
          srcs := [PTX.Opnd.reg 778] } } :=
  codeSlice_at shardCode_ok (i := 377) rfl

theorem code_1402 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1402]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2131], srcs := [PTX.Opnd.reg 7182, PTX.Opnd.imm 6] } } :=
  codeSlice_at shardCode_ok (i := 378) rfl

theorem code_1403 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1403]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1149], srcs := [PTX.Opnd.reg 1148, PTX.Opnd.reg 2131] } } :=
  codeSlice_at shardCode_ok (i := 379) rfl

theorem code_1404 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1404]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 64, src := PTX.DType.int (PTX.IType.u) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 7758, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1149] } } :=
  codeSlice_at shardCode_ok (i := 380) rfl

theorem code_1405 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1405]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7759], srcs := [PTX.Opnd.reg 7302, PTX.Opnd.reg 7758] } } :=
  codeSlice_at shardCode_ok (i := 381) rfl

theorem code_1406 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1406]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [none, some 2132], srcs := [PTX.Opnd.reg 7759] } } :=
  codeSlice_at shardCode_ok (i := 382) rfl

theorem code_1407 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1407]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2133], srcs := [PTX.Opnd.reg 1149, PTX.Opnd.reg 2132] } } :=
  codeSlice_at shardCode_ok (i := 383) rfl

theorem code_1408 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1408]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 2134], srcs := [PTX.Opnd.reg 2133, PTX.Opnd.reg 1093] } } :=
  codeSlice_at shardCode_ok (i := 384) rfl

theorem code_1409 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1409]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2135], srcs := [PTX.Opnd.reg 2134, PTX.Opnd.reg 2132] } } :=
  codeSlice_at shardCode_ok (i := 385) rfl

theorem code_1410 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1410]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1150], srcs := [PTX.Opnd.reg 2135, PTX.Opnd.reg 1094] } } :=
  codeSlice_at shardCode_ok (i := 386) rfl

theorem code_1411 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1411]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ge) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 210],
          srcs := [PTX.Opnd.reg 1149, PTX.Opnd.reg 1086] } } :=
  codeSlice_at shardCode_ok (i := 387) rfl

theorem code_1412 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1412]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7183],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 388) rfl

theorem code_1413 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1413]? = some
    { guard := some (210, false), op := PTX.Op.bra 1417 false } :=
  codeSlice_at shardCode_ok (i := 389) rfl

theorem code_1414 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1414]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 7764], srcs := [PTX.Opnd.reg 1150, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 390) rfl

theorem code_1415 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1415]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7765], srcs := [PTX.Opnd.reg 7763, PTX.Opnd.reg 7764] } } :=
  codeSlice_at shardCode_ok (i := 391) rfl

theorem code_1416 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1416]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7765 64, off := 0 }, dsts := [some 7183], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 392) rfl

theorem code_1417 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1417]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 7766], srcs := [PTX.Opnd.reg 7182, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 393) rfl

theorem code_1418 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1418]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7767], srcs := [PTX.Opnd.reg 7295, PTX.Opnd.reg 7766] } } :=
  codeSlice_at shardCode_ok (i := 394) rfl

theorem code_1419 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1419]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7767 64, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 7183], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 395) rfl

theorem code_1420 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1420]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7768], srcs := [PTX.Opnd.reg 7294, PTX.Opnd.reg 7766] } } :=
  codeSlice_at shardCode_ok (i := 396) rfl

theorem code_1421 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1421]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2136], srcs := [PTX.Opnd.reg 1150, PTX.Opnd.reg 1663] } } :=
  codeSlice_at shardCode_ok (i := 397) rfl

theorem code_1422 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1422]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2137], srcs := [PTX.Opnd.reg 1149, PTX.Opnd.reg 2136] } } :=
  codeSlice_at shardCode_ok (i := 398) rfl

theorem code_1423 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1423]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7768 64, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 2137], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 399) rfl

theorem code_1424 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1424]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7182],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 400) (by kernel_rfl)

theorem code_1425 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1425]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 778],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 401) (by kernel_rfl)

theorem code_1426 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1426]? = some
    { guard := some (11, false), op := PTX.Op.bra 1401 false } :=
  codeSlice_at shardCode_ok (i := 402) (by kernel_rfl)

theorem code_1427 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1427]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2139], srcs := [PTX.Opnd.reg 7179, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 403) (by kernel_rfl)

theorem code_1428 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1428]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1151], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 2139] } } :=
  codeSlice_at shardCode_ok (i := 404) (by kernel_rfl)

theorem code_1429 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1429]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2138], srcs := [PTX.Opnd.reg 1151, PTX.Opnd.imm 56] } } :=
  codeSlice_at shardCode_ok (i := 405) (by kernel_rfl)

theorem code_1430 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1430]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9617 2138 0 (PTX.Opnd.reg 7180) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 406) (by kernel_rfl)

theorem code_1431 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1431]? = some
    { guard := some (9617, false), op := PTX.Op.bra 1433 true } :=
  codeSlice_at shardCode_ok (i := 407) (by kernel_rfl)

theorem code_1432 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1432]? = some
    { guard := none, op := PTX.Op.bra 1430 true } :=
  codeSlice_at shardCode_ok (i := 408) (by kernel_rfl)

theorem code_1433 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1433]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9539],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 409) (by kernel_rfl)

theorem code_1434 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1434]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 779],
          srcs := [PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 410) (by kernel_rfl)

theorem code_1435 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1435]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 12],
          srcs := [PTX.Opnd.reg 779] } } :=
  codeSlice_at shardCode_ok (i := 411) (by kernel_rfl)

theorem code_1436 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1436]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7769], srcs := [PTX.Opnd.reg 9539, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 412) (by kernel_rfl)

theorem code_1437 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1437]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7770], srcs := [PTX.Opnd.reg 7295, PTX.Opnd.reg 7769] } } :=
  codeSlice_at shardCode_ok (i := 413) (by kernel_rfl)

theorem code_1438 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1438]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.s) 32, vec := 1,
          ext := PTX.MemExt.sign 64, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7770 64, off := 0 }, dsts := [some 7771], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 414) (by kernel_rfl)

theorem code_1439 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1439]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7772], srcs := [PTX.Opnd.reg 7294, PTX.Opnd.reg 7769] } } :=
  codeSlice_at shardCode_ok (i := 415) (by kernel_rfl)

theorem code_1440 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1440]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.s) 32, vec := 1,
          ext := PTX.MemExt.sign 64, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7772 64, off := 0 }, dsts := [some 7773], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 416) (by kernel_rfl)

theorem code_1441 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1441]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7774], srcs := [PTX.Opnd.reg 7495, PTX.Opnd.reg 7771] } } :=
  codeSlice_at shardCode_ok (i := 417) (by kernel_rfl)

theorem code_1442 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1442]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7775],
          srcs := [PTX.Opnd.reg 7493, PTX.Opnd.reg 7773, PTX.Opnd.reg 7774] } } :=
  codeSlice_at shardCode_ok (i := 418) (by kernel_rfl)

theorem code_1443 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1443]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7776], srcs := [PTX.Opnd.reg 7775, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 419) (by kernel_rfl)

theorem code_1444 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1444]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7777], srcs := [PTX.Opnd.reg 7300, PTX.Opnd.reg 7776] } } :=
  codeSlice_at shardCode_ok (i := 420) (by kernel_rfl)

theorem code_1445 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1445]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7778], srcs := [PTX.Opnd.reg 9539, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 421) (by kernel_rfl)

theorem code_1446 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1446]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7779], srcs := [PTX.Opnd.reg 7293, PTX.Opnd.reg 7778] } } :=
  codeSlice_at shardCode_ok (i := 422) (by kernel_rfl)

theorem code_1447 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1447]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7779 64, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 7777], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 423) (by kernel_rfl)

theorem code_1448 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1448]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9539],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 424) (by kernel_rfl)

theorem code_1449 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1449]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 779],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 425) (by kernel_rfl)

theorem code_1450 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1450]? = some
    { guard := some (12, false), op := PTX.Op.bra 1435 false } :=
  codeSlice_at shardCode_ok (i := 426) (by kernel_rfl)

theorem code_1451 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1451]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2142], srcs := [PTX.Opnd.reg 1147, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 427) (by kernel_rfl)

theorem code_1452 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1452]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2143], srcs := [PTX.Opnd.reg 1061, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 428) (by kernel_rfl)

theorem code_1453 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1453]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2144], srcs := [PTX.Opnd.reg 2143, PTX.Opnd.imm 896] } } :=
  codeSlice_at shardCode_ok (i := 429) (by kernel_rfl)

theorem code_1454 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1454]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2145], srcs := [PTX.Opnd.reg 2144, PTX.Opnd.reg 2142] } } :=
  codeSlice_at shardCode_ok (i := 430) (by kernel_rfl)

theorem code_1455 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1455]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2146], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 2145] } } :=
  codeSlice_at shardCode_ok (i := 431) (by kernel_rfl)

theorem code_1456 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1456]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2147], srcs := [PTX.Opnd.reg 2146, PTX.Opnd.imm 69632] } } :=
  codeSlice_at shardCode_ok (i := 432) (by kernel_rfl)

theorem code_1457 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1457]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 2148], srcs := [PTX.Opnd.reg 2147, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 433) (by kernel_rfl)

theorem code_1458 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1458]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2149], srcs := [PTX.Opnd.reg 2148, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 434) (by kernel_rfl)

theorem code_1459 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1459]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1152], srcs := [PTX.Opnd.reg 2149, PTX.Opnd.reg 2147] } } :=
  codeSlice_at shardCode_ok (i := 435) (by kernel_rfl)

theorem code_1460 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1460]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2150], srcs := [PTX.Opnd.reg 2146, PTX.Opnd.imm 68608] } } :=
  codeSlice_at shardCode_ok (i := 436) (by kernel_rfl)

theorem code_1461 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1461]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 2151], srcs := [PTX.Opnd.reg 2150, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 437) (by kernel_rfl)

theorem code_1462 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1462]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2152], srcs := [PTX.Opnd.reg 2151, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 438) (by kernel_rfl)

theorem code_1463 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1463]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1153], srcs := [PTX.Opnd.reg 2152, PTX.Opnd.reg 2150] } } :=
  codeSlice_at shardCode_ok (i := 439) (by kernel_rfl)

theorem code_1464 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1464]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2153], srcs := [PTX.Opnd.reg 1146, PTX.Opnd.reg 1145] } } :=
  codeSlice_at shardCode_ok (i := 440) (by kernel_rfl)

theorem code_1465 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1465]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2154], srcs := [PTX.Opnd.reg 1086, PTX.Opnd.reg 2153] } } :=
  codeSlice_at shardCode_ok (i := 441) (by kernel_rfl)

theorem code_1466 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1466]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 211], srcs := [PTX.Opnd.reg 1144, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 442) (by kernel_rfl)

theorem code_1467 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1467]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2155],
          srcs := [PTX.Opnd.imm 0, PTX.Opnd.reg 2154, PTX.Opnd.reg 211] } } :=
  codeSlice_at shardCode_ok (i := 443) (by kernel_rfl)

theorem code_1468 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1468]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 212], srcs := [PTX.Opnd.reg 2155, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 444) (by kernel_rfl)

theorem code_1469 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1469]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 2, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7293 64, off := 0 }, dsts := [some 2156, some 2157],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 445) (by kernel_rfl)

theorem code_1470 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1470]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2158], srcs := [PTX.Opnd.reg 2156, PTX.Opnd.imm 0, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 446) (by kernel_rfl)

theorem code_1471 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1471]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2159], srcs := [PTX.Opnd.reg 2157, PTX.Opnd.imm 0, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 447) (by kernel_rfl)

theorem code_1472 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1472]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7780],
          srcs := [PTX.Opnd.reg 2158, PTX.Opnd.reg 2159] } } :=
  codeSlice_at shardCode_ok (i := 448) (by kernel_rfl)

theorem code_1473 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1473]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7782], srcs := [PTX.Opnd.reg 7780, PTX.Opnd.reg 7781] } } :=
  codeSlice_at shardCode_ok (i := 449) (by kernel_rfl)

theorem code_1474 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1474]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2160], srcs := [PTX.Opnd.reg 7179, PTX.Opnd.imm 15] } } :=
  codeSlice_at shardCode_ok (i := 450) (by kernel_rfl)

theorem code_1475 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1475]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2161], srcs := [PTX.Opnd.reg 1153, PTX.Opnd.reg 2160] } } :=
  codeSlice_at shardCode_ok (i := 451) (by kernel_rfl)

theorem code_1476 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1476]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1154],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 212] } } :=
  codeSlice_at shardCode_ok (i := 452) (by kernel_rfl)

theorem code_1477 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1477]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2161 0 7782 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1154))
        none } :=
  codeSlice_at shardCode_ok (i := 453) (by kernel_rfl)

theorem code_1478 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1478]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2161 16384 7782 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1154))
        none } :=
  codeSlice_at shardCode_ok (i := 454) (by kernel_rfl)

theorem code_1479 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1479]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 213], srcs := [PTX.Opnd.reg 2155, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 455) (by kernel_rfl)

theorem code_1480 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1480]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2162], srcs := [PTX.Opnd.reg 2156, PTX.Opnd.imm 1, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 456) (by kernel_rfl)

theorem code_1481 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1481]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2163], srcs := [PTX.Opnd.reg 2157, PTX.Opnd.imm 1, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 457) (by kernel_rfl)

theorem code_1482 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1482]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7783],
          srcs := [PTX.Opnd.reg 2162, PTX.Opnd.reg 2163] } } :=
  codeSlice_at shardCode_ok (i := 458) (by kernel_rfl)

theorem code_1483 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1483]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7784], srcs := [PTX.Opnd.reg 7783, PTX.Opnd.reg 7781] } } :=
  codeSlice_at shardCode_ok (i := 459) (by kernel_rfl)

theorem code_1484 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1484]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2164], srcs := [PTX.Opnd.reg 1152, PTX.Opnd.reg 2160] } } :=
  codeSlice_at shardCode_ok (i := 460) (by kernel_rfl)

theorem code_1485 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1485]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1155],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 213] } } :=
  codeSlice_at shardCode_ok (i := 461) (by kernel_rfl)

theorem code_1486 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1486]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2164 0 7784 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1155))
        none } :=
  codeSlice_at shardCode_ok (i := 462) (by kernel_rfl)

theorem code_1487 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1487]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2164 16384 7784 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1155))
        none } :=
  codeSlice_at shardCode_ok (i := 463) (by kernel_rfl)

theorem code_1488 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1488]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 214], srcs := [PTX.Opnd.reg 2155, PTX.Opnd.imm 16] } } :=
  codeSlice_at shardCode_ok (i := 464) (by kernel_rfl)

theorem code_1489 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1489]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2165], srcs := [PTX.Opnd.reg 2156, PTX.Opnd.imm 2, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 465) (by kernel_rfl)

theorem code_1490 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1490]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2166], srcs := [PTX.Opnd.reg 2157, PTX.Opnd.imm 2, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 466) (by kernel_rfl)

theorem code_1491 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1491]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7785],
          srcs := [PTX.Opnd.reg 2165, PTX.Opnd.reg 2166] } } :=
  codeSlice_at shardCode_ok (i := 467) (by kernel_rfl)

theorem code_1492 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1492]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7786], srcs := [PTX.Opnd.reg 7785, PTX.Opnd.reg 7781] } } :=
  codeSlice_at shardCode_ok (i := 468) (by kernel_rfl)

theorem code_1493 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1493]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1156],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 214] } } :=
  codeSlice_at shardCode_ok (i := 469) (by kernel_rfl)

theorem code_1494 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1494]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2161 2048 7786 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1156))
        none } :=
  codeSlice_at shardCode_ok (i := 470) (by kernel_rfl)

theorem code_1495 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1495]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2161 18432 7786 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1156))
        none } :=
  codeSlice_at shardCode_ok (i := 471) (by kernel_rfl)

theorem code_1496 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1496]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 215], srcs := [PTX.Opnd.reg 2155, PTX.Opnd.imm 24] } } :=
  codeSlice_at shardCode_ok (i := 472) (by kernel_rfl)

theorem code_1497 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1497]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2167], srcs := [PTX.Opnd.reg 2156, PTX.Opnd.imm 3, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 473) (by kernel_rfl)

theorem code_1498 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1498]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2168], srcs := [PTX.Opnd.reg 2157, PTX.Opnd.imm 3, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 474) (by kernel_rfl)

theorem code_1499 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1499]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7787],
          srcs := [PTX.Opnd.reg 2167, PTX.Opnd.reg 2168] } } :=
  codeSlice_at shardCode_ok (i := 475) (by kernel_rfl)

theorem code_1500 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1500]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7788], srcs := [PTX.Opnd.reg 7787, PTX.Opnd.reg 7781] } } :=
  codeSlice_at shardCode_ok (i := 476) (by kernel_rfl)

theorem code_1501 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1501]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1157],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 215] } } :=
  codeSlice_at shardCode_ok (i := 477) (by kernel_rfl)

theorem code_1502 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1502]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2164 2048 7788 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1157))
        none } :=
  codeSlice_at shardCode_ok (i := 478) (by kernel_rfl)

theorem code_1503 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1503]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2164 18432 7788 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1157))
        none } :=
  codeSlice_at shardCode_ok (i := 479) (by kernel_rfl)

theorem code_1504 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1504]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 216], srcs := [PTX.Opnd.reg 2155, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 480) (by kernel_rfl)

theorem code_1505 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1505]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2169], srcs := [PTX.Opnd.reg 2156, PTX.Opnd.imm 4, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 481) (by kernel_rfl)

theorem code_1506 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1506]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2170], srcs := [PTX.Opnd.reg 2157, PTX.Opnd.imm 4, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 482) (by kernel_rfl)

theorem code_1507 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1507]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7789],
          srcs := [PTX.Opnd.reg 2169, PTX.Opnd.reg 2170] } } :=
  codeSlice_at shardCode_ok (i := 483) (by kernel_rfl)

theorem code_1508 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1508]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7790], srcs := [PTX.Opnd.reg 7789, PTX.Opnd.reg 7781] } } :=
  codeSlice_at shardCode_ok (i := 484) (by kernel_rfl)

theorem code_1509 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1509]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1158],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 216] } } :=
  codeSlice_at shardCode_ok (i := 485) (by kernel_rfl)

theorem code_1510 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1510]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2161 4096 7790 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1158))
        none } :=
  codeSlice_at shardCode_ok (i := 486) (by kernel_rfl)

theorem code_1511 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1511]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2161 20480 7790 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1158))
        none } :=
  codeSlice_at shardCode_ok (i := 487) (by kernel_rfl)

theorem code_1512 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1512]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 217], srcs := [PTX.Opnd.reg 2155, PTX.Opnd.imm 40] } } :=
  codeSlice_at shardCode_ok (i := 488) (by kernel_rfl)

theorem code_1513 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1513]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2171], srcs := [PTX.Opnd.reg 2156, PTX.Opnd.imm 5, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 489) (by kernel_rfl)

theorem code_1514 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1514]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2172], srcs := [PTX.Opnd.reg 2157, PTX.Opnd.imm 5, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 490) (by kernel_rfl)

theorem code_1515 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1515]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7791],
          srcs := [PTX.Opnd.reg 2171, PTX.Opnd.reg 2172] } } :=
  codeSlice_at shardCode_ok (i := 491) (by kernel_rfl)

theorem code_1516 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1516]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7792], srcs := [PTX.Opnd.reg 7791, PTX.Opnd.reg 7781] } } :=
  codeSlice_at shardCode_ok (i := 492) (by kernel_rfl)

theorem code_1517 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1517]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1159],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 217] } } :=
  codeSlice_at shardCode_ok (i := 493) (by kernel_rfl)

theorem code_1518 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1518]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2164 4096 7792 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1159))
        none } :=
  codeSlice_at shardCode_ok (i := 494) (by kernel_rfl)

theorem code_1519 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1519]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2164 20480 7792 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1159))
        none } :=
  codeSlice_at shardCode_ok (i := 495) (by kernel_rfl)

theorem code_1520 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1520]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 218], srcs := [PTX.Opnd.reg 2155, PTX.Opnd.imm 48] } } :=
  codeSlice_at shardCode_ok (i := 496) (by kernel_rfl)

theorem code_1521 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1521]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2173], srcs := [PTX.Opnd.reg 2156, PTX.Opnd.imm 6, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 497) (by kernel_rfl)

theorem code_1522 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1522]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2174], srcs := [PTX.Opnd.reg 2157, PTX.Opnd.imm 6, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 498) (by kernel_rfl)

theorem code_1523 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1523]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7793],
          srcs := [PTX.Opnd.reg 2173, PTX.Opnd.reg 2174] } } :=
  codeSlice_at shardCode_ok (i := 499) (by kernel_rfl)

theorem code_1524 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1524]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7794], srcs := [PTX.Opnd.reg 7793, PTX.Opnd.reg 7781] } } :=
  codeSlice_at shardCode_ok (i := 500) (by kernel_rfl)

theorem code_1525 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1525]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1160],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 218] } } :=
  codeSlice_at shardCode_ok (i := 501) (by kernel_rfl)

theorem code_1526 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1526]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2161 6144 7794 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1160))
        none } :=
  codeSlice_at shardCode_ok (i := 502) (by kernel_rfl)

theorem code_1527 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1527]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2161 22528 7794 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1160))
        none } :=
  codeSlice_at shardCode_ok (i := 503) (by kernel_rfl)

theorem code_1528 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1528]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 219], srcs := [PTX.Opnd.reg 2155, PTX.Opnd.imm 56] } } :=
  codeSlice_at shardCode_ok (i := 504) (by kernel_rfl)

theorem code_1529 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1529]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2175], srcs := [PTX.Opnd.reg 2156, PTX.Opnd.imm 7, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 505) (by kernel_rfl)

theorem code_1530 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1530]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2176], srcs := [PTX.Opnd.reg 2157, PTX.Opnd.imm 7, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 506) (by kernel_rfl)

theorem code_1531 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1531]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7795],
          srcs := [PTX.Opnd.reg 2175, PTX.Opnd.reg 2176] } } :=
  codeSlice_at shardCode_ok (i := 507) (by kernel_rfl)

theorem code_1532 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1532]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7796], srcs := [PTX.Opnd.reg 7795, PTX.Opnd.reg 7781] } } :=
  codeSlice_at shardCode_ok (i := 508) (by kernel_rfl)

theorem code_1533 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1533]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1161],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 219] } } :=
  codeSlice_at shardCode_ok (i := 509) (by kernel_rfl)

theorem code_1534 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1534]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2164 6144 7796 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1161))
        none } :=
  codeSlice_at shardCode_ok (i := 510) (by kernel_rfl)

theorem code_1535 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1535]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2164 22528 7796 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1161))
        none } :=
  codeSlice_at shardCode_ok (i := 511) (by kernel_rfl)

end PTX.Kernels.TmlFa4Fwd.Flow

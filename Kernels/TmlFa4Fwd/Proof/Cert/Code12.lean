-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Cert.Shard12

@[expose] public section

set_option linter.style.longLine false

namespace PTX.Kernels.TmlFa4Fwd.Flow
open PTX PTX.V5.Cert PTX.Kernels.TmlFa4Fwd.Proof.Shard12

theorem code_6144 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6144]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9774], srcs := [PTX.Opnd.reg 9772, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 0) rfl

theorem code_6145 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6145]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9775], srcs := [PTX.Opnd.reg 9774, PTX.Opnd.reg 9773] } } :=
  codeSlice_at shardCode_ok (i := 1) rfl

theorem code_6146 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6146]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4680],
          srcs := [PTX.Opnd.reg 9775] } } :=
  codeSlice_at shardCode_ok (i := 2) rfl

theorem code_6147 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6147]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9776],
          srcs := [PTX.Opnd.reg 4684] } } :=
  codeSlice_at shardCode_ok (i := 3) rfl

theorem code_6148 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6148]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9777],
          srcs := [PTX.Opnd.reg 4685] } } :=
  codeSlice_at shardCode_ok (i := 4) rfl

theorem code_6149 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6149]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9778], srcs := [PTX.Opnd.reg 9776, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 5) rfl

theorem code_6150 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6150]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9779], srcs := [PTX.Opnd.reg 9778, PTX.Opnd.reg 9777] } } :=
  codeSlice_at shardCode_ok (i := 6) rfl

theorem code_6151 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6151]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4683],
          srcs := [PTX.Opnd.reg 9779] } } :=
  codeSlice_at shardCode_ok (i := 7) rfl

theorem code_6152 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6152]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9603],
          srcs := [PTX.Opnd.reg 4680, PTX.Opnd.reg 4683] } } :=
  codeSlice_at shardCode_ok (i := 8) rfl

theorem code_6153 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6153]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4782], srcs := [PTX.Opnd.reg 1425, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 9) rfl

theorem code_6154 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6154]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4783], srcs := [PTX.Opnd.reg 1426, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 10) rfl

theorem code_6155 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6155]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8536],
          srcs := [PTX.Opnd.reg 4782, PTX.Opnd.reg 4783] } } :=
  codeSlice_at shardCode_ok (i := 11) rfl

theorem code_6156 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6156]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8537],
          srcs := [PTX.Opnd.reg 8536, PTX.Opnd.reg 8511] } } :=
  codeSlice_at shardCode_ok (i := 12) rfl

theorem code_6157 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6157]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4687, some 4690], srcs := [PTX.Opnd.reg 8537] } } :=
  codeSlice_at shardCode_ok (i := 13) rfl

theorem code_6158 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6158]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8538],
          srcs := [PTX.Opnd.reg 8537, PTX.Opnd.reg 8511] } } :=
  codeSlice_at shardCode_ok (i := 14) rfl

theorem code_6159 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6159]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8539],
          srcs := [PTX.Opnd.reg 8536, PTX.Opnd.reg 8538] } } :=
  codeSlice_at shardCode_ok (i := 15) rfl

theorem code_6160 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6160]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8540],
          srcs := [PTX.Opnd.reg 8516, PTX.Opnd.reg 8539, PTX.Opnd.reg 8515] } } :=
  codeSlice_at shardCode_ok (i := 16) rfl

theorem code_6161 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6161]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8541],
          srcs := [PTX.Opnd.reg 8540, PTX.Opnd.reg 8539, PTX.Opnd.reg 8518] } } :=
  codeSlice_at shardCode_ok (i := 17) rfl

theorem code_6162 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6162]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8542],
          srcs := [PTX.Opnd.reg 8541, PTX.Opnd.reg 8539, PTX.Opnd.reg 8520] } } :=
  codeSlice_at shardCode_ok (i := 18) rfl

theorem code_6163 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6163]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4688, some 4691], srcs := [PTX.Opnd.reg 8542] } } :=
  codeSlice_at shardCode_ok (i := 19) rfl

theorem code_6164 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6164]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9780],
          srcs := [PTX.Opnd.reg 4687] } } :=
  codeSlice_at shardCode_ok (i := 20) rfl

theorem code_6165 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6165]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9781],
          srcs := [PTX.Opnd.reg 4688] } } :=
  codeSlice_at shardCode_ok (i := 21) rfl

theorem code_6166 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6166]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9782], srcs := [PTX.Opnd.reg 9780, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 22) rfl

theorem code_6167 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6167]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9783], srcs := [PTX.Opnd.reg 9782, PTX.Opnd.reg 9781] } } :=
  codeSlice_at shardCode_ok (i := 23) rfl

theorem code_6168 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6168]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4686],
          srcs := [PTX.Opnd.reg 9783] } } :=
  codeSlice_at shardCode_ok (i := 24) rfl

theorem code_6169 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6169]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9784],
          srcs := [PTX.Opnd.reg 4690] } } :=
  codeSlice_at shardCode_ok (i := 25) rfl

theorem code_6170 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6170]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9785],
          srcs := [PTX.Opnd.reg 4691] } } :=
  codeSlice_at shardCode_ok (i := 26) rfl

theorem code_6171 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6171]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9786], srcs := [PTX.Opnd.reg 9784, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 27) rfl

theorem code_6172 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6172]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9787], srcs := [PTX.Opnd.reg 9786, PTX.Opnd.reg 9785] } } :=
  codeSlice_at shardCode_ok (i := 28) rfl

theorem code_6173 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6173]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4689],
          srcs := [PTX.Opnd.reg 9787] } } :=
  codeSlice_at shardCode_ok (i := 29) rfl

theorem code_6174 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6174]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9604],
          srcs := [PTX.Opnd.reg 4686, PTX.Opnd.reg 4689] } } :=
  codeSlice_at shardCode_ok (i := 30) rfl

theorem code_6175 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6175]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4784], srcs := [PTX.Opnd.reg 1427] } } :=
  codeSlice_at shardCode_ok (i := 31) rfl

theorem code_6176 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6176]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4785], srcs := [PTX.Opnd.reg 1428] } } :=
  codeSlice_at shardCode_ok (i := 32) rfl

theorem code_6177 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6177]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9541],
          srcs := [PTX.Opnd.reg 4784, PTX.Opnd.reg 4785] } } :=
  codeSlice_at shardCode_ok (i := 33) rfl

theorem code_6178 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6178]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4786], srcs := [PTX.Opnd.reg 1429] } } :=
  codeSlice_at shardCode_ok (i := 34) rfl

theorem code_6179 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6179]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4787], srcs := [PTX.Opnd.reg 1430] } } :=
  codeSlice_at shardCode_ok (i := 35) rfl

theorem code_6180 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6180]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9542],
          srcs := [PTX.Opnd.reg 4786, PTX.Opnd.reg 4787] } } :=
  codeSlice_at shardCode_ok (i := 36) rfl

theorem code_6181 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6181]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4788], srcs := [PTX.Opnd.reg 1431] } } :=
  codeSlice_at shardCode_ok (i := 37) rfl

theorem code_6182 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6182]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4789], srcs := [PTX.Opnd.reg 1432] } } :=
  codeSlice_at shardCode_ok (i := 38) rfl

theorem code_6183 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6183]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9543],
          srcs := [PTX.Opnd.reg 4788, PTX.Opnd.reg 4789] } } :=
  codeSlice_at shardCode_ok (i := 39) rfl

theorem code_6184 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6184]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4790], srcs := [PTX.Opnd.reg 1433] } } :=
  codeSlice_at shardCode_ok (i := 40) rfl

theorem code_6185 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6185]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4791], srcs := [PTX.Opnd.reg 1434] } } :=
  codeSlice_at shardCode_ok (i := 41) rfl

theorem code_6186 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6186]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9544],
          srcs := [PTX.Opnd.reg 4790, PTX.Opnd.reg 4791] } } :=
  codeSlice_at shardCode_ok (i := 42) rfl

theorem code_6187 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6187]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4792], srcs := [PTX.Opnd.reg 1435] } } :=
  codeSlice_at shardCode_ok (i := 43) rfl

theorem code_6188 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6188]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4793], srcs := [PTX.Opnd.reg 1436] } } :=
  codeSlice_at shardCode_ok (i := 44) rfl

theorem code_6189 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6189]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9545],
          srcs := [PTX.Opnd.reg 4792, PTX.Opnd.reg 4793] } } :=
  codeSlice_at shardCode_ok (i := 45) rfl

theorem code_6190 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6190]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4794], srcs := [PTX.Opnd.reg 1437] } } :=
  codeSlice_at shardCode_ok (i := 46) rfl

theorem code_6191 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6191]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4795], srcs := [PTX.Opnd.reg 1438] } } :=
  codeSlice_at shardCode_ok (i := 47) rfl

theorem code_6192 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6192]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9546],
          srcs := [PTX.Opnd.reg 4794, PTX.Opnd.reg 4795] } } :=
  codeSlice_at shardCode_ok (i := 48) rfl

theorem code_6193 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6193]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4796], srcs := [PTX.Opnd.reg 1439, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 49) rfl

theorem code_6194 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6194]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4797], srcs := [PTX.Opnd.reg 1440, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 50) rfl

theorem code_6195 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6195]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8543],
          srcs := [PTX.Opnd.reg 4796, PTX.Opnd.reg 4797] } } :=
  codeSlice_at shardCode_ok (i := 51) rfl

theorem code_6196 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6196]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8544],
          srcs := [PTX.Opnd.reg 8543, PTX.Opnd.reg 8511] } } :=
  codeSlice_at shardCode_ok (i := 52) rfl

theorem code_6197 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6197]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4693, some 4696], srcs := [PTX.Opnd.reg 8544] } } :=
  codeSlice_at shardCode_ok (i := 53) rfl

theorem code_6198 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6198]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8545],
          srcs := [PTX.Opnd.reg 8544, PTX.Opnd.reg 8511] } } :=
  codeSlice_at shardCode_ok (i := 54) rfl

theorem code_6199 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6199]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8546],
          srcs := [PTX.Opnd.reg 8543, PTX.Opnd.reg 8545] } } :=
  codeSlice_at shardCode_ok (i := 55) rfl

theorem code_6200 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6200]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8547],
          srcs := [PTX.Opnd.reg 8516, PTX.Opnd.reg 8546, PTX.Opnd.reg 8515] } } :=
  codeSlice_at shardCode_ok (i := 56) rfl

theorem code_6201 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6201]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8548],
          srcs := [PTX.Opnd.reg 8547, PTX.Opnd.reg 8546, PTX.Opnd.reg 8518] } } :=
  codeSlice_at shardCode_ok (i := 57) rfl

theorem code_6202 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6202]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8549],
          srcs := [PTX.Opnd.reg 8548, PTX.Opnd.reg 8546, PTX.Opnd.reg 8520] } } :=
  codeSlice_at shardCode_ok (i := 58) rfl

theorem code_6203 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6203]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4694, some 4697], srcs := [PTX.Opnd.reg 8549] } } :=
  codeSlice_at shardCode_ok (i := 59) rfl

theorem code_6204 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6204]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9788],
          srcs := [PTX.Opnd.reg 4693] } } :=
  codeSlice_at shardCode_ok (i := 60) rfl

theorem code_6205 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6205]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9789],
          srcs := [PTX.Opnd.reg 4694] } } :=
  codeSlice_at shardCode_ok (i := 61) rfl

theorem code_6206 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6206]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9790], srcs := [PTX.Opnd.reg 9788, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 62) rfl

theorem code_6207 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6207]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9791], srcs := [PTX.Opnd.reg 9790, PTX.Opnd.reg 9789] } } :=
  codeSlice_at shardCode_ok (i := 63) rfl

theorem code_6208 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6208]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4692],
          srcs := [PTX.Opnd.reg 9791] } } :=
  codeSlice_at shardCode_ok (i := 64) rfl

theorem code_6209 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6209]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9792],
          srcs := [PTX.Opnd.reg 4696] } } :=
  codeSlice_at shardCode_ok (i := 65) rfl

theorem code_6210 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6210]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9793],
          srcs := [PTX.Opnd.reg 4697] } } :=
  codeSlice_at shardCode_ok (i := 66) rfl

theorem code_6211 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6211]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9794], srcs := [PTX.Opnd.reg 9792, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 67) rfl

theorem code_6212 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6212]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9795], srcs := [PTX.Opnd.reg 9794, PTX.Opnd.reg 9793] } } :=
  codeSlice_at shardCode_ok (i := 68) rfl

theorem code_6213 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6213]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4695],
          srcs := [PTX.Opnd.reg 9795] } } :=
  codeSlice_at shardCode_ok (i := 69) rfl

theorem code_6214 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6214]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9547],
          srcs := [PTX.Opnd.reg 4692, PTX.Opnd.reg 4695] } } :=
  codeSlice_at shardCode_ok (i := 70) rfl

theorem code_6215 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6215]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4798], srcs := [PTX.Opnd.reg 1441, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 71) rfl

theorem code_6216 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6216]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4799], srcs := [PTX.Opnd.reg 1442, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 72) rfl

theorem code_6217 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6217]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8550],
          srcs := [PTX.Opnd.reg 4798, PTX.Opnd.reg 4799] } } :=
  codeSlice_at shardCode_ok (i := 73) rfl

theorem code_6218 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6218]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8551],
          srcs := [PTX.Opnd.reg 8550, PTX.Opnd.reg 8511] } } :=
  codeSlice_at shardCode_ok (i := 74) rfl

theorem code_6219 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6219]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4699, some 4702], srcs := [PTX.Opnd.reg 8551] } } :=
  codeSlice_at shardCode_ok (i := 75) rfl

theorem code_6220 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6220]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8552],
          srcs := [PTX.Opnd.reg 8551, PTX.Opnd.reg 8511] } } :=
  codeSlice_at shardCode_ok (i := 76) rfl

theorem code_6221 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6221]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8553],
          srcs := [PTX.Opnd.reg 8550, PTX.Opnd.reg 8552] } } :=
  codeSlice_at shardCode_ok (i := 77) rfl

theorem code_6222 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6222]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8554],
          srcs := [PTX.Opnd.reg 8516, PTX.Opnd.reg 8553, PTX.Opnd.reg 8515] } } :=
  codeSlice_at shardCode_ok (i := 78) rfl

theorem code_6223 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6223]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8555],
          srcs := [PTX.Opnd.reg 8554, PTX.Opnd.reg 8553, PTX.Opnd.reg 8518] } } :=
  codeSlice_at shardCode_ok (i := 79) rfl

theorem code_6224 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6224]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8556],
          srcs := [PTX.Opnd.reg 8555, PTX.Opnd.reg 8553, PTX.Opnd.reg 8520] } } :=
  codeSlice_at shardCode_ok (i := 80) rfl

theorem code_6225 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6225]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4700, some 4703], srcs := [PTX.Opnd.reg 8556] } } :=
  codeSlice_at shardCode_ok (i := 81) rfl

theorem code_6226 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6226]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9796],
          srcs := [PTX.Opnd.reg 4699] } } :=
  codeSlice_at shardCode_ok (i := 82) rfl

theorem code_6227 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6227]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9797],
          srcs := [PTX.Opnd.reg 4700] } } :=
  codeSlice_at shardCode_ok (i := 83) rfl

theorem code_6228 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6228]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9798], srcs := [PTX.Opnd.reg 9796, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 84) rfl

theorem code_6229 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6229]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9799], srcs := [PTX.Opnd.reg 9798, PTX.Opnd.reg 9797] } } :=
  codeSlice_at shardCode_ok (i := 85) rfl

theorem code_6230 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6230]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4698],
          srcs := [PTX.Opnd.reg 9799] } } :=
  codeSlice_at shardCode_ok (i := 86) rfl

theorem code_6231 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6231]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9800],
          srcs := [PTX.Opnd.reg 4702] } } :=
  codeSlice_at shardCode_ok (i := 87) rfl

theorem code_6232 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6232]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9801],
          srcs := [PTX.Opnd.reg 4703] } } :=
  codeSlice_at shardCode_ok (i := 88) rfl

theorem code_6233 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6233]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9802], srcs := [PTX.Opnd.reg 9800, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 89) rfl

theorem code_6234 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6234]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9803], srcs := [PTX.Opnd.reg 9802, PTX.Opnd.reg 9801] } } :=
  codeSlice_at shardCode_ok (i := 90) rfl

theorem code_6235 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6235]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4701],
          srcs := [PTX.Opnd.reg 9803] } } :=
  codeSlice_at shardCode_ok (i := 91) rfl

theorem code_6236 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6236]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9548],
          srcs := [PTX.Opnd.reg 4698, PTX.Opnd.reg 4701] } } :=
  codeSlice_at shardCode_ok (i := 92) rfl

theorem code_6237 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6237]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4800], srcs := [PTX.Opnd.reg 1443] } } :=
  codeSlice_at shardCode_ok (i := 93) rfl

theorem code_6238 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6238]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4801], srcs := [PTX.Opnd.reg 1444] } } :=
  codeSlice_at shardCode_ok (i := 94) rfl

theorem code_6239 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6239]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9549],
          srcs := [PTX.Opnd.reg 4800, PTX.Opnd.reg 4801] } } :=
  codeSlice_at shardCode_ok (i := 95) rfl

theorem code_6240 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6240]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4802], srcs := [PTX.Opnd.reg 1445] } } :=
  codeSlice_at shardCode_ok (i := 96) rfl

theorem code_6241 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6241]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4803], srcs := [PTX.Opnd.reg 1446] } } :=
  codeSlice_at shardCode_ok (i := 97) rfl

theorem code_6242 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6242]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9550],
          srcs := [PTX.Opnd.reg 4802, PTX.Opnd.reg 4803] } } :=
  codeSlice_at shardCode_ok (i := 98) rfl

theorem code_6243 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6243]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4804], srcs := [PTX.Opnd.reg 1447] } } :=
  codeSlice_at shardCode_ok (i := 99) rfl

theorem code_6244 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6244]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4805], srcs := [PTX.Opnd.reg 1448] } } :=
  codeSlice_at shardCode_ok (i := 100) rfl

theorem code_6245 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6245]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9551],
          srcs := [PTX.Opnd.reg 4804, PTX.Opnd.reg 4805] } } :=
  codeSlice_at shardCode_ok (i := 101) rfl

theorem code_6246 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6246]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4806], srcs := [PTX.Opnd.reg 1449] } } :=
  codeSlice_at shardCode_ok (i := 102) rfl

theorem code_6247 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6247]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4807], srcs := [PTX.Opnd.reg 1450] } } :=
  codeSlice_at shardCode_ok (i := 103) rfl

theorem code_6248 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6248]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9552],
          srcs := [PTX.Opnd.reg 4806, PTX.Opnd.reg 4807] } } :=
  codeSlice_at shardCode_ok (i := 104) rfl

theorem code_6249 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6249]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4808], srcs := [PTX.Opnd.reg 1451] } } :=
  codeSlice_at shardCode_ok (i := 105) rfl

theorem code_6250 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6250]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4809], srcs := [PTX.Opnd.reg 1452] } } :=
  codeSlice_at shardCode_ok (i := 106) rfl

theorem code_6251 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6251]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9553],
          srcs := [PTX.Opnd.reg 4808, PTX.Opnd.reg 4809] } } :=
  codeSlice_at shardCode_ok (i := 107) rfl

theorem code_6252 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6252]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4810], srcs := [PTX.Opnd.reg 1453] } } :=
  codeSlice_at shardCode_ok (i := 108) rfl

theorem code_6253 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6253]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4811], srcs := [PTX.Opnd.reg 1454] } } :=
  codeSlice_at shardCode_ok (i := 109) rfl

theorem code_6254 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6254]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9554],
          srcs := [PTX.Opnd.reg 4810, PTX.Opnd.reg 4811] } } :=
  codeSlice_at shardCode_ok (i := 110) rfl

theorem code_6255 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6255]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4812], srcs := [PTX.Opnd.reg 1455, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 111) rfl

theorem code_6256 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6256]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4813], srcs := [PTX.Opnd.reg 1456, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 112) rfl

theorem code_6257 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6257]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8557],
          srcs := [PTX.Opnd.reg 4812, PTX.Opnd.reg 4813] } } :=
  codeSlice_at shardCode_ok (i := 113) rfl

theorem code_6258 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6258]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8558],
          srcs := [PTX.Opnd.reg 8557, PTX.Opnd.reg 8511] } } :=
  codeSlice_at shardCode_ok (i := 114) rfl

theorem code_6259 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6259]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4705, some 4708], srcs := [PTX.Opnd.reg 8558] } } :=
  codeSlice_at shardCode_ok (i := 115) rfl

theorem code_6260 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6260]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8559],
          srcs := [PTX.Opnd.reg 8558, PTX.Opnd.reg 8511] } } :=
  codeSlice_at shardCode_ok (i := 116) rfl

theorem code_6261 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6261]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8560],
          srcs := [PTX.Opnd.reg 8557, PTX.Opnd.reg 8559] } } :=
  codeSlice_at shardCode_ok (i := 117) rfl

theorem code_6262 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6262]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8561],
          srcs := [PTX.Opnd.reg 8516, PTX.Opnd.reg 8560, PTX.Opnd.reg 8515] } } :=
  codeSlice_at shardCode_ok (i := 118) rfl

theorem code_6263 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6263]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8562],
          srcs := [PTX.Opnd.reg 8561, PTX.Opnd.reg 8560, PTX.Opnd.reg 8518] } } :=
  codeSlice_at shardCode_ok (i := 119) rfl

theorem code_6264 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6264]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8563],
          srcs := [PTX.Opnd.reg 8562, PTX.Opnd.reg 8560, PTX.Opnd.reg 8520] } } :=
  codeSlice_at shardCode_ok (i := 120) rfl

theorem code_6265 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6265]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4706, some 4709], srcs := [PTX.Opnd.reg 8563] } } :=
  codeSlice_at shardCode_ok (i := 121) rfl

theorem code_6266 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6266]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9804],
          srcs := [PTX.Opnd.reg 4705] } } :=
  codeSlice_at shardCode_ok (i := 122) rfl

theorem code_6267 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6267]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9805],
          srcs := [PTX.Opnd.reg 4706] } } :=
  codeSlice_at shardCode_ok (i := 123) rfl

theorem code_6268 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6268]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9806], srcs := [PTX.Opnd.reg 9804, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 124) rfl

theorem code_6269 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6269]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9807], srcs := [PTX.Opnd.reg 9806, PTX.Opnd.reg 9805] } } :=
  codeSlice_at shardCode_ok (i := 125) rfl

theorem code_6270 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6270]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4704],
          srcs := [PTX.Opnd.reg 9807] } } :=
  codeSlice_at shardCode_ok (i := 126) rfl

theorem code_6271 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6271]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9808],
          srcs := [PTX.Opnd.reg 4708] } } :=
  codeSlice_at shardCode_ok (i := 127) rfl

theorem code_6272 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6272]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9809],
          srcs := [PTX.Opnd.reg 4709] } } :=
  codeSlice_at shardCode_ok (i := 128) rfl

theorem code_6273 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6273]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9810], srcs := [PTX.Opnd.reg 9808, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 129) rfl

theorem code_6274 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6274]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9811], srcs := [PTX.Opnd.reg 9810, PTX.Opnd.reg 9809] } } :=
  codeSlice_at shardCode_ok (i := 130) rfl

theorem code_6275 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6275]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4707],
          srcs := [PTX.Opnd.reg 9811] } } :=
  codeSlice_at shardCode_ok (i := 131) rfl

theorem code_6276 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6276]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9555],
          srcs := [PTX.Opnd.reg 4704, PTX.Opnd.reg 4707] } } :=
  codeSlice_at shardCode_ok (i := 132) rfl

theorem code_6277 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6277]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4814], srcs := [PTX.Opnd.reg 1457, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 133) rfl

theorem code_6278 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6278]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4815], srcs := [PTX.Opnd.reg 1458, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 134) rfl

theorem code_6279 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6279]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8564],
          srcs := [PTX.Opnd.reg 4814, PTX.Opnd.reg 4815] } } :=
  codeSlice_at shardCode_ok (i := 135) rfl

theorem code_6280 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6280]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8565],
          srcs := [PTX.Opnd.reg 8564, PTX.Opnd.reg 8511] } } :=
  codeSlice_at shardCode_ok (i := 136) rfl

theorem code_6281 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6281]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4711, some 4713], srcs := [PTX.Opnd.reg 8565] } } :=
  codeSlice_at shardCode_ok (i := 137) rfl

theorem code_6282 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6282]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8566],
          srcs := [PTX.Opnd.reg 8565, PTX.Opnd.reg 8511] } } :=
  codeSlice_at shardCode_ok (i := 138) rfl

theorem code_6283 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6283]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8567],
          srcs := [PTX.Opnd.reg 8564, PTX.Opnd.reg 8566] } } :=
  codeSlice_at shardCode_ok (i := 139) rfl

theorem code_6284 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6284]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8568],
          srcs := [PTX.Opnd.reg 8516, PTX.Opnd.reg 8567, PTX.Opnd.reg 8515] } } :=
  codeSlice_at shardCode_ok (i := 140) rfl

theorem code_6285 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6285]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8569],
          srcs := [PTX.Opnd.reg 8568, PTX.Opnd.reg 8567, PTX.Opnd.reg 8518] } } :=
  codeSlice_at shardCode_ok (i := 141) rfl

theorem code_6286 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6286]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8570],
          srcs := [PTX.Opnd.reg 8569, PTX.Opnd.reg 8567, PTX.Opnd.reg 8520] } } :=
  codeSlice_at shardCode_ok (i := 142) rfl

theorem code_6287 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6287]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4712, some 4714], srcs := [PTX.Opnd.reg 8570] } } :=
  codeSlice_at shardCode_ok (i := 143) rfl

theorem code_6288 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6288]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9812],
          srcs := [PTX.Opnd.reg 4711] } } :=
  codeSlice_at shardCode_ok (i := 144) rfl

theorem code_6289 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6289]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9813],
          srcs := [PTX.Opnd.reg 4712] } } :=
  codeSlice_at shardCode_ok (i := 145) rfl

theorem code_6290 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6290]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9814], srcs := [PTX.Opnd.reg 9812, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 146) rfl

theorem code_6291 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6291]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9815], srcs := [PTX.Opnd.reg 9814, PTX.Opnd.reg 9813] } } :=
  codeSlice_at shardCode_ok (i := 147) rfl

theorem code_6292 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6292]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4710],
          srcs := [PTX.Opnd.reg 9815] } } :=
  codeSlice_at shardCode_ok (i := 148) rfl

theorem code_6293 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6293]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9816],
          srcs := [PTX.Opnd.reg 4713] } } :=
  codeSlice_at shardCode_ok (i := 149) rfl

theorem code_6294 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6294]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9817],
          srcs := [PTX.Opnd.reg 4714] } } :=
  codeSlice_at shardCode_ok (i := 150) rfl

theorem code_6295 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6295]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9818], srcs := [PTX.Opnd.reg 9816, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 151) rfl

theorem code_6296 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6296]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9819], srcs := [PTX.Opnd.reg 9818, PTX.Opnd.reg 9817] } } :=
  codeSlice_at shardCode_ok (i := 152) rfl

theorem code_6297 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6297]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7252],
          srcs := [PTX.Opnd.reg 9819] } } :=
  codeSlice_at shardCode_ok (i := 153) rfl

theorem code_6298 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6298]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9556],
          srcs := [PTX.Opnd.reg 4710, PTX.Opnd.reg 1458] } } :=
  codeSlice_at shardCode_ok (i := 154) rfl

theorem code_6299 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6299]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4816],
          srcs := [PTX.Opnd.imm 128, PTX.Opnd.imm 0, PTX.Opnd.reg 637] } } :=
  codeSlice_at shardCode_ok (i := 155) rfl

theorem code_6300 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6300]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 4817],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.tid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 156) rfl

theorem code_6301 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6301]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4818], srcs := [PTX.Opnd.reg 4817, PTX.Opnd.imm 16] } } :=
  codeSlice_at shardCode_ok (i := 157) rfl

theorem code_6302 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6302]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4819], srcs := [PTX.Opnd.reg 4818, PTX.Opnd.imm 6291456] } } :=
  codeSlice_at shardCode_ok (i := 158) rfl

theorem code_6303 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6303]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4820], srcs := [PTX.Opnd.reg 4816, PTX.Opnd.reg 4819] } } :=
  codeSlice_at shardCode_ok (i := 159) rfl

theorem code_6304 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6304]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4821], srcs := [PTX.Opnd.reg 4820, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 160) rfl

theorem code_6305 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6305]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4822], srcs := [PTX.Opnd.reg 4820, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 161) rfl

theorem code_6306 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6306]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4823], srcs := [PTX.Opnd.reg 4820, PTX.Opnd.imm 96] } } :=
  codeSlice_at shardCode_ok (i := 162) rfl

theorem code_6307 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6307]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4824], srcs := [PTX.Opnd.reg 4820, PTX.Opnd.imm 80] } } :=
  codeSlice_at shardCode_ok (i := 163) rfl

theorem code_6308 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6308]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4825, some 4826], srcs := [PTX.Opnd.reg 9557] } } :=
  codeSlice_at shardCode_ok (i := 164) rfl

theorem code_6309 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6309]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4827], srcs := [PTX.Opnd.reg 4825] } } :=
  codeSlice_at shardCode_ok (i := 165) rfl

theorem code_6310 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6310]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4828], srcs := [PTX.Opnd.reg 4826] } } :=
  codeSlice_at shardCode_ok (i := 166) rfl

theorem code_6311 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6311]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4829, some 4830], srcs := [PTX.Opnd.reg 9558] } } :=
  codeSlice_at shardCode_ok (i := 167) rfl

theorem code_6312 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6312]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4831], srcs := [PTX.Opnd.reg 4829] } } :=
  codeSlice_at shardCode_ok (i := 168) rfl

theorem code_6313 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6313]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4832], srcs := [PTX.Opnd.reg 4830] } } :=
  codeSlice_at shardCode_ok (i := 169) rfl

theorem code_6314 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6314]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4833, some 4834], srcs := [PTX.Opnd.reg 9559] } } :=
  codeSlice_at shardCode_ok (i := 170) rfl

theorem code_6315 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6315]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4835], srcs := [PTX.Opnd.reg 4833] } } :=
  codeSlice_at shardCode_ok (i := 171) rfl

theorem code_6316 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6316]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4836], srcs := [PTX.Opnd.reg 4834] } } :=
  codeSlice_at shardCode_ok (i := 172) rfl

theorem code_6317 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6317]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4837, some 4838], srcs := [PTX.Opnd.reg 9560] } } :=
  codeSlice_at shardCode_ok (i := 173) rfl

theorem code_6318 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6318]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4839], srcs := [PTX.Opnd.reg 4837] } } :=
  codeSlice_at shardCode_ok (i := 174) rfl

theorem code_6319 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6319]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4840], srcs := [PTX.Opnd.reg 4838] } } :=
  codeSlice_at shardCode_ok (i := 175) rfl

theorem code_6320 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6320]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4841, some 4842], srcs := [PTX.Opnd.reg 9561] } } :=
  codeSlice_at shardCode_ok (i := 176) rfl

theorem code_6321 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6321]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4843], srcs := [PTX.Opnd.reg 4841] } } :=
  codeSlice_at shardCode_ok (i := 177) rfl

theorem code_6322 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6322]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4844], srcs := [PTX.Opnd.reg 4842] } } :=
  codeSlice_at shardCode_ok (i := 178) rfl

theorem code_6323 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6323]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4845, some 4846], srcs := [PTX.Opnd.reg 9562] } } :=
  codeSlice_at shardCode_ok (i := 179) rfl

theorem code_6324 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6324]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4847], srcs := [PTX.Opnd.reg 4845] } } :=
  codeSlice_at shardCode_ok (i := 180) rfl

theorem code_6325 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6325]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4848], srcs := [PTX.Opnd.reg 4846] } } :=
  codeSlice_at shardCode_ok (i := 181) rfl

theorem code_6326 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6326]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4849, some 4850], srcs := [PTX.Opnd.reg 9563] } } :=
  codeSlice_at shardCode_ok (i := 182) rfl

theorem code_6327 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6327]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4851], srcs := [PTX.Opnd.reg 4849] } } :=
  codeSlice_at shardCode_ok (i := 183) rfl

theorem code_6328 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6328]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4852], srcs := [PTX.Opnd.reg 4850] } } :=
  codeSlice_at shardCode_ok (i := 184) rfl

theorem code_6329 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6329]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4853, some 4854], srcs := [PTX.Opnd.reg 9564] } } :=
  codeSlice_at shardCode_ok (i := 185) rfl

theorem code_6330 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6330]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4855], srcs := [PTX.Opnd.reg 4853] } } :=
  codeSlice_at shardCode_ok (i := 186) rfl

theorem code_6331 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6331]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4856], srcs := [PTX.Opnd.reg 4854] } } :=
  codeSlice_at shardCode_ok (i := 187) rfl

theorem code_6332 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6332]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4857, some 4858], srcs := [PTX.Opnd.reg 9565] } } :=
  codeSlice_at shardCode_ok (i := 188) rfl

theorem code_6333 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6333]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4859], srcs := [PTX.Opnd.reg 4857] } } :=
  codeSlice_at shardCode_ok (i := 189) rfl

theorem code_6334 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6334]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4860], srcs := [PTX.Opnd.reg 4858] } } :=
  codeSlice_at shardCode_ok (i := 190) rfl

theorem code_6335 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6335]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4861, some 4862], srcs := [PTX.Opnd.reg 9566] } } :=
  codeSlice_at shardCode_ok (i := 191) rfl

theorem code_6336 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6336]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4863], srcs := [PTX.Opnd.reg 4861] } } :=
  codeSlice_at shardCode_ok (i := 192) rfl

theorem code_6337 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6337]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4864], srcs := [PTX.Opnd.reg 4862] } } :=
  codeSlice_at shardCode_ok (i := 193) rfl

theorem code_6338 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6338]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4865, some 4866], srcs := [PTX.Opnd.reg 9567] } } :=
  codeSlice_at shardCode_ok (i := 194) rfl

theorem code_6339 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6339]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4867], srcs := [PTX.Opnd.reg 4865] } } :=
  codeSlice_at shardCode_ok (i := 195) rfl

theorem code_6340 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6340]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4868], srcs := [PTX.Opnd.reg 4866] } } :=
  codeSlice_at shardCode_ok (i := 196) rfl

theorem code_6341 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6341]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4869, some 4870], srcs := [PTX.Opnd.reg 9568] } } :=
  codeSlice_at shardCode_ok (i := 197) rfl

theorem code_6342 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6342]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4871], srcs := [PTX.Opnd.reg 4869] } } :=
  codeSlice_at shardCode_ok (i := 198) rfl

theorem code_6343 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6343]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4872], srcs := [PTX.Opnd.reg 4870] } } :=
  codeSlice_at shardCode_ok (i := 199) rfl

theorem code_6344 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6344]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4873, some 4874], srcs := [PTX.Opnd.reg 9569] } } :=
  codeSlice_at shardCode_ok (i := 200) rfl

theorem code_6345 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6345]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4875], srcs := [PTX.Opnd.reg 4873] } } :=
  codeSlice_at shardCode_ok (i := 201) rfl

theorem code_6346 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6346]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4876], srcs := [PTX.Opnd.reg 4874] } } :=
  codeSlice_at shardCode_ok (i := 202) rfl

theorem code_6347 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6347]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4877, some 4878], srcs := [PTX.Opnd.reg 9570] } } :=
  codeSlice_at shardCode_ok (i := 203) rfl

theorem code_6348 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6348]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4879], srcs := [PTX.Opnd.reg 4877] } } :=
  codeSlice_at shardCode_ok (i := 204) rfl

theorem code_6349 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6349]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4880], srcs := [PTX.Opnd.reg 4878] } } :=
  codeSlice_at shardCode_ok (i := 205) rfl

theorem code_6350 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6350]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4881, some 4882], srcs := [PTX.Opnd.reg 9571] } } :=
  codeSlice_at shardCode_ok (i := 206) rfl

theorem code_6351 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6351]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4883], srcs := [PTX.Opnd.reg 4881] } } :=
  codeSlice_at shardCode_ok (i := 207) rfl

theorem code_6352 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6352]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4884], srcs := [PTX.Opnd.reg 4882] } } :=
  codeSlice_at shardCode_ok (i := 208) rfl

theorem code_6353 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6353]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4885, some 4886], srcs := [PTX.Opnd.reg 9572] } } :=
  codeSlice_at shardCode_ok (i := 209) rfl

theorem code_6354 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6354]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4887], srcs := [PTX.Opnd.reg 4885] } } :=
  codeSlice_at shardCode_ok (i := 210) rfl

theorem code_6355 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6355]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4888], srcs := [PTX.Opnd.reg 4886] } } :=
  codeSlice_at shardCode_ok (i := 211) rfl

theorem code_6356 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6356]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4889, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4884, PTX.Opnd.reg 4883] } } :=
  codeSlice_at shardCode_ok (i := 212) rfl

theorem code_6357 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6357]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4890, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4888, PTX.Opnd.reg 4887] } } :=
  codeSlice_at shardCode_ok (i := 213) rfl

theorem code_6358 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6358]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8571],
          srcs := [PTX.Opnd.reg 4889, PTX.Opnd.reg 4890] } } :=
  codeSlice_at shardCode_ok (i := 214) rfl

theorem code_6359 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6359]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4891, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4876, PTX.Opnd.reg 4875] } } :=
  codeSlice_at shardCode_ok (i := 215) rfl

theorem code_6360 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6360]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4892, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4880, PTX.Opnd.reg 4879] } } :=
  codeSlice_at shardCode_ok (i := 216) rfl

theorem code_6361 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6361]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8572],
          srcs := [PTX.Opnd.reg 4891, PTX.Opnd.reg 4892] } } :=
  codeSlice_at shardCode_ok (i := 217) rfl

theorem code_6362 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6362]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4893, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4868, PTX.Opnd.reg 4867] } } :=
  codeSlice_at shardCode_ok (i := 218) rfl

theorem code_6363 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6363]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4894, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4872, PTX.Opnd.reg 4871] } } :=
  codeSlice_at shardCode_ok (i := 219) rfl

theorem code_6364 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6364]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8573],
          srcs := [PTX.Opnd.reg 4893, PTX.Opnd.reg 4894] } } :=
  codeSlice_at shardCode_ok (i := 220) rfl

theorem code_6365 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6365]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4895, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4860, PTX.Opnd.reg 4859] } } :=
  codeSlice_at shardCode_ok (i := 221) rfl

theorem code_6366 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6366]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4896, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4864, PTX.Opnd.reg 4863] } } :=
  codeSlice_at shardCode_ok (i := 222) rfl

theorem code_6367 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6367]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8574],
          srcs := [PTX.Opnd.reg 4895, PTX.Opnd.reg 4896] } } :=
  codeSlice_at shardCode_ok (i := 223) rfl

theorem code_6368 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6368]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4897, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4852, PTX.Opnd.reg 4851] } } :=
  codeSlice_at shardCode_ok (i := 224) rfl

theorem code_6369 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6369]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4898, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4856, PTX.Opnd.reg 4855] } } :=
  codeSlice_at shardCode_ok (i := 225) rfl

theorem code_6370 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6370]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8575],
          srcs := [PTX.Opnd.reg 4897, PTX.Opnd.reg 4898] } } :=
  codeSlice_at shardCode_ok (i := 226) rfl

theorem code_6371 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6371]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4899, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4844, PTX.Opnd.reg 4843] } } :=
  codeSlice_at shardCode_ok (i := 227) rfl

theorem code_6372 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6372]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4900, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4848, PTX.Opnd.reg 4847] } } :=
  codeSlice_at shardCode_ok (i := 228) rfl

theorem code_6373 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6373]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8576],
          srcs := [PTX.Opnd.reg 4899, PTX.Opnd.reg 4900] } } :=
  codeSlice_at shardCode_ok (i := 229) rfl

theorem code_6374 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6374]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4901, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4836, PTX.Opnd.reg 4835] } } :=
  codeSlice_at shardCode_ok (i := 230) rfl

theorem code_6375 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6375]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4902, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4840, PTX.Opnd.reg 4839] } } :=
  codeSlice_at shardCode_ok (i := 231) rfl

theorem code_6376 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6376]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8577],
          srcs := [PTX.Opnd.reg 4901, PTX.Opnd.reg 4902] } } :=
  codeSlice_at shardCode_ok (i := 232) rfl

theorem code_6377 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6377]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4903, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4828, PTX.Opnd.reg 4827] } } :=
  codeSlice_at shardCode_ok (i := 233) rfl

theorem code_6378 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6378]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4904, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4832, PTX.Opnd.reg 4831] } } :=
  codeSlice_at shardCode_ok (i := 234) rfl

theorem code_6379 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6379]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8578],
          srcs := [PTX.Opnd.reg 4903, PTX.Opnd.reg 4904] } } :=
  codeSlice_at shardCode_ok (i := 235) rfl

theorem code_6380 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6380]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4905, none], srcs := [PTX.Opnd.reg 9556] } } :=
  codeSlice_at shardCode_ok (i := 236) rfl

theorem code_6381 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6381]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4906, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 7252, PTX.Opnd.reg 4905] } } :=
  codeSlice_at shardCode_ok (i := 237) rfl

theorem code_6382 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6382]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4907, some 4908], srcs := [PTX.Opnd.reg 9555] } } :=
  codeSlice_at shardCode_ok (i := 238) rfl

theorem code_6383 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6383]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4909, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4908, PTX.Opnd.reg 4907] } } :=
  codeSlice_at shardCode_ok (i := 239) rfl

theorem code_6384 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6384]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8579],
          srcs := [PTX.Opnd.reg 4909, PTX.Opnd.reg 4906] } } :=
  codeSlice_at shardCode_ok (i := 240) rfl

theorem code_6385 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6385]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4910, some 4911], srcs := [PTX.Opnd.reg 9553] } } :=
  codeSlice_at shardCode_ok (i := 241) rfl

theorem code_6386 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6386]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4912, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4911, PTX.Opnd.reg 4910] } } :=
  codeSlice_at shardCode_ok (i := 242) rfl

theorem code_6387 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6387]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4913, some 4914], srcs := [PTX.Opnd.reg 9554] } } :=
  codeSlice_at shardCode_ok (i := 243) rfl

theorem code_6388 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6388]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4915, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4914, PTX.Opnd.reg 4913] } } :=
  codeSlice_at shardCode_ok (i := 244) rfl

theorem code_6389 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6389]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8580],
          srcs := [PTX.Opnd.reg 4912, PTX.Opnd.reg 4915] } } :=
  codeSlice_at shardCode_ok (i := 245) rfl

theorem code_6390 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6390]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4916, some 4917], srcs := [PTX.Opnd.reg 9551] } } :=
  codeSlice_at shardCode_ok (i := 246) rfl

theorem code_6391 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6391]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4918, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4917, PTX.Opnd.reg 4916] } } :=
  codeSlice_at shardCode_ok (i := 247) rfl

theorem code_6392 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6392]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4919, some 4920], srcs := [PTX.Opnd.reg 9552] } } :=
  codeSlice_at shardCode_ok (i := 248) rfl

theorem code_6393 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6393]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4921, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4920, PTX.Opnd.reg 4919] } } :=
  codeSlice_at shardCode_ok (i := 249) rfl

theorem code_6394 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6394]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8581],
          srcs := [PTX.Opnd.reg 4918, PTX.Opnd.reg 4921] } } :=
  codeSlice_at shardCode_ok (i := 250) rfl

theorem code_6395 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6395]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4922, some 4923], srcs := [PTX.Opnd.reg 9549] } } :=
  codeSlice_at shardCode_ok (i := 251) rfl

theorem code_6396 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6396]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4924, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4923, PTX.Opnd.reg 4922] } } :=
  codeSlice_at shardCode_ok (i := 252) rfl

theorem code_6397 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6397]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4925, some 4926], srcs := [PTX.Opnd.reg 9550] } } :=
  codeSlice_at shardCode_ok (i := 253) rfl

theorem code_6398 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6398]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4927, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4926, PTX.Opnd.reg 4925] } } :=
  codeSlice_at shardCode_ok (i := 254) rfl

theorem code_6399 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6399]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8582],
          srcs := [PTX.Opnd.reg 4924, PTX.Opnd.reg 4927] } } :=
  codeSlice_at shardCode_ok (i := 255) rfl

theorem code_6400 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6400]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4928, some 4929], srcs := [PTX.Opnd.reg 9547] } } :=
  codeSlice_at shardCode_ok (i := 256) rfl

theorem code_6401 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6401]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4930, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4929, PTX.Opnd.reg 4928] } } :=
  codeSlice_at shardCode_ok (i := 257) rfl

theorem code_6402 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6402]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4931, some 4932], srcs := [PTX.Opnd.reg 9548] } } :=
  codeSlice_at shardCode_ok (i := 258) rfl

theorem code_6403 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6403]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4933, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4932, PTX.Opnd.reg 4931] } } :=
  codeSlice_at shardCode_ok (i := 259) rfl

theorem code_6404 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6404]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8583],
          srcs := [PTX.Opnd.reg 4930, PTX.Opnd.reg 4933] } } :=
  codeSlice_at shardCode_ok (i := 260) rfl

theorem code_6405 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6405]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4934, some 4935], srcs := [PTX.Opnd.reg 9545] } } :=
  codeSlice_at shardCode_ok (i := 261) rfl

theorem code_6406 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6406]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4936, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4935, PTX.Opnd.reg 4934] } } :=
  codeSlice_at shardCode_ok (i := 262) rfl

theorem code_6407 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6407]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4937, some 4938], srcs := [PTX.Opnd.reg 9546] } } :=
  codeSlice_at shardCode_ok (i := 263) rfl

theorem code_6408 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6408]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4939, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4938, PTX.Opnd.reg 4937] } } :=
  codeSlice_at shardCode_ok (i := 264) rfl

theorem code_6409 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6409]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8584],
          srcs := [PTX.Opnd.reg 4936, PTX.Opnd.reg 4939] } } :=
  codeSlice_at shardCode_ok (i := 265) rfl

theorem code_6410 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6410]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4940, some 4941], srcs := [PTX.Opnd.reg 9543] } } :=
  codeSlice_at shardCode_ok (i := 266) rfl

theorem code_6411 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6411]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4942, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4941, PTX.Opnd.reg 4940] } } :=
  codeSlice_at shardCode_ok (i := 267) rfl

theorem code_6412 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6412]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4943, some 4944], srcs := [PTX.Opnd.reg 9544] } } :=
  codeSlice_at shardCode_ok (i := 268) rfl

theorem code_6413 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6413]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4945, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4944, PTX.Opnd.reg 4943] } } :=
  codeSlice_at shardCode_ok (i := 269) rfl

theorem code_6414 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6414]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8585],
          srcs := [PTX.Opnd.reg 4942, PTX.Opnd.reg 4945] } } :=
  codeSlice_at shardCode_ok (i := 270) rfl

theorem code_6415 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6415]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4946, some 4947], srcs := [PTX.Opnd.reg 9541] } } :=
  codeSlice_at shardCode_ok (i := 271) rfl

theorem code_6416 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6416]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4948, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4947, PTX.Opnd.reg 4946] } } :=
  codeSlice_at shardCode_ok (i := 272) rfl

theorem code_6417 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6417]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4949, some 4950], srcs := [PTX.Opnd.reg 9542] } } :=
  codeSlice_at shardCode_ok (i := 273) rfl

theorem code_6418 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6418]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4951, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4950, PTX.Opnd.reg 4949] } } :=
  codeSlice_at shardCode_ok (i := 274) rfl

theorem code_6419 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6419]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8586],
          srcs := [PTX.Opnd.reg 4948, PTX.Opnd.reg 4951] } } :=
  codeSlice_at shardCode_ok (i := 275) rfl

theorem code_6420 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6420]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4952, some 4953], srcs := [PTX.Opnd.reg 9603] } } :=
  codeSlice_at shardCode_ok (i := 276) rfl

theorem code_6421 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6421]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4954, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4953, PTX.Opnd.reg 4952] } } :=
  codeSlice_at shardCode_ok (i := 277) rfl

theorem code_6422 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6422]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4955, some 4956], srcs := [PTX.Opnd.reg 9604] } } :=
  codeSlice_at shardCode_ok (i := 278) rfl

theorem code_6423 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6423]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4957, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4956, PTX.Opnd.reg 4955] } } :=
  codeSlice_at shardCode_ok (i := 279) rfl

theorem code_6424 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6424]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8587],
          srcs := [PTX.Opnd.reg 4954, PTX.Opnd.reg 4957] } } :=
  codeSlice_at shardCode_ok (i := 280) rfl

theorem code_6425 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6425]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4958, some 4959], srcs := [PTX.Opnd.reg 9601] } } :=
  codeSlice_at shardCode_ok (i := 281) rfl

theorem code_6426 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6426]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4960, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4959, PTX.Opnd.reg 4958] } } :=
  codeSlice_at shardCode_ok (i := 282) rfl

theorem code_6427 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6427]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4961, some 4962], srcs := [PTX.Opnd.reg 9602] } } :=
  codeSlice_at shardCode_ok (i := 283) rfl

theorem code_6428 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6428]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4963, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4962, PTX.Opnd.reg 4961] } } :=
  codeSlice_at shardCode_ok (i := 284) rfl

theorem code_6429 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6429]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8588],
          srcs := [PTX.Opnd.reg 4960, PTX.Opnd.reg 4963] } } :=
  codeSlice_at shardCode_ok (i := 285) rfl

theorem code_6430 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6430]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4964, some 4965], srcs := [PTX.Opnd.reg 9599] } } :=
  codeSlice_at shardCode_ok (i := 286) rfl

theorem code_6431 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6431]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4966, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4965, PTX.Opnd.reg 4964] } } :=
  codeSlice_at shardCode_ok (i := 287) rfl

theorem code_6432 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6432]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4967, some 4968], srcs := [PTX.Opnd.reg 9600] } } :=
  codeSlice_at shardCode_ok (i := 288) rfl

theorem code_6433 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6433]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4969, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4968, PTX.Opnd.reg 4967] } } :=
  codeSlice_at shardCode_ok (i := 289) rfl

theorem code_6434 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6434]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8589],
          srcs := [PTX.Opnd.reg 4966, PTX.Opnd.reg 4969] } } :=
  codeSlice_at shardCode_ok (i := 290) rfl

theorem code_6435 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6435]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4970, some 4971], srcs := [PTX.Opnd.reg 9597] } } :=
  codeSlice_at shardCode_ok (i := 291) rfl

theorem code_6436 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6436]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4972, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4971, PTX.Opnd.reg 4970] } } :=
  codeSlice_at shardCode_ok (i := 292) rfl

theorem code_6437 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6437]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4973, some 4974], srcs := [PTX.Opnd.reg 9598] } } :=
  codeSlice_at shardCode_ok (i := 293) rfl

theorem code_6438 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6438]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4975, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4974, PTX.Opnd.reg 4973] } } :=
  codeSlice_at shardCode_ok (i := 294) rfl

theorem code_6439 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6439]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8590],
          srcs := [PTX.Opnd.reg 4972, PTX.Opnd.reg 4975] } } :=
  codeSlice_at shardCode_ok (i := 295) rfl

theorem code_6440 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6440]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4976, some 4977], srcs := [PTX.Opnd.reg 9595] } } :=
  codeSlice_at shardCode_ok (i := 296) rfl

theorem code_6441 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6441]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4978, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4977, PTX.Opnd.reg 4976] } } :=
  codeSlice_at shardCode_ok (i := 297) rfl

theorem code_6442 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6442]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4979, some 4980], srcs := [PTX.Opnd.reg 9596] } } :=
  codeSlice_at shardCode_ok (i := 298) rfl

theorem code_6443 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6443]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4981, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4980, PTX.Opnd.reg 4979] } } :=
  codeSlice_at shardCode_ok (i := 299) rfl

theorem code_6444 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6444]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8591],
          srcs := [PTX.Opnd.reg 4978, PTX.Opnd.reg 4981] } } :=
  codeSlice_at shardCode_ok (i := 300) rfl

theorem code_6445 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6445]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4982, some 4983], srcs := [PTX.Opnd.reg 9593] } } :=
  codeSlice_at shardCode_ok (i := 301) rfl

theorem code_6446 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6446]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4984, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4983, PTX.Opnd.reg 4982] } } :=
  codeSlice_at shardCode_ok (i := 302) rfl

theorem code_6447 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6447]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4985, some 4986], srcs := [PTX.Opnd.reg 9594] } } :=
  codeSlice_at shardCode_ok (i := 303) rfl

theorem code_6448 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6448]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4987, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4986, PTX.Opnd.reg 4985] } } :=
  codeSlice_at shardCode_ok (i := 304) rfl

theorem code_6449 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6449]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8592],
          srcs := [PTX.Opnd.reg 4984, PTX.Opnd.reg 4987] } } :=
  codeSlice_at shardCode_ok (i := 305) rfl

theorem code_6450 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6450]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4988, some 4989], srcs := [PTX.Opnd.reg 9591] } } :=
  codeSlice_at shardCode_ok (i := 306) rfl

theorem code_6451 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6451]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4990, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4989, PTX.Opnd.reg 4988] } } :=
  codeSlice_at shardCode_ok (i := 307) rfl

theorem code_6452 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6452]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4991, some 4992], srcs := [PTX.Opnd.reg 9592] } } :=
  codeSlice_at shardCode_ok (i := 308) rfl

theorem code_6453 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6453]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4993, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4992, PTX.Opnd.reg 4991] } } :=
  codeSlice_at shardCode_ok (i := 309) rfl

theorem code_6454 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6454]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8593],
          srcs := [PTX.Opnd.reg 4990, PTX.Opnd.reg 4993] } } :=
  codeSlice_at shardCode_ok (i := 310) rfl

theorem code_6455 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6455]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4994, some 4995], srcs := [PTX.Opnd.reg 9589] } } :=
  codeSlice_at shardCode_ok (i := 311) rfl

theorem code_6456 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6456]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4996, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4995, PTX.Opnd.reg 4994] } } :=
  codeSlice_at shardCode_ok (i := 312) rfl

theorem code_6457 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6457]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4997, some 4998], srcs := [PTX.Opnd.reg 9590] } } :=
  codeSlice_at shardCode_ok (i := 313) rfl

theorem code_6458 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6458]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 4999, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 4998, PTX.Opnd.reg 4997] } } :=
  codeSlice_at shardCode_ok (i := 314) rfl

theorem code_6459 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6459]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8594],
          srcs := [PTX.Opnd.reg 4996, PTX.Opnd.reg 4999] } } :=
  codeSlice_at shardCode_ok (i := 315) rfl

theorem code_6460 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6460]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5000, some 5001], srcs := [PTX.Opnd.reg 9587] } } :=
  codeSlice_at shardCode_ok (i := 316) rfl

theorem code_6461 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6461]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5002, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5001, PTX.Opnd.reg 5000] } } :=
  codeSlice_at shardCode_ok (i := 317) rfl

theorem code_6462 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6462]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5003, some 5004], srcs := [PTX.Opnd.reg 9588] } } :=
  codeSlice_at shardCode_ok (i := 318) rfl

theorem code_6463 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6463]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5005, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5004, PTX.Opnd.reg 5003] } } :=
  codeSlice_at shardCode_ok (i := 319) rfl

theorem code_6464 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6464]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8595],
          srcs := [PTX.Opnd.reg 5002, PTX.Opnd.reg 5005] } } :=
  codeSlice_at shardCode_ok (i := 320) rfl

theorem code_6465 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6465]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5006, some 5007], srcs := [PTX.Opnd.reg 9585] } } :=
  codeSlice_at shardCode_ok (i := 321) rfl

theorem code_6466 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6466]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5008, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5007, PTX.Opnd.reg 5006] } } :=
  codeSlice_at shardCode_ok (i := 322) rfl

theorem code_6467 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6467]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5009, some 5010], srcs := [PTX.Opnd.reg 9586] } } :=
  codeSlice_at shardCode_ok (i := 323) rfl

theorem code_6468 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6468]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5011, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5010, PTX.Opnd.reg 5009] } } :=
  codeSlice_at shardCode_ok (i := 324) rfl

theorem code_6469 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6469]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8596],
          srcs := [PTX.Opnd.reg 5008, PTX.Opnd.reg 5011] } } :=
  codeSlice_at shardCode_ok (i := 325) rfl

theorem code_6470 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6470]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5012, some 5013], srcs := [PTX.Opnd.reg 9583] } } :=
  codeSlice_at shardCode_ok (i := 326) rfl

theorem code_6471 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6471]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5014, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5013, PTX.Opnd.reg 5012] } } :=
  codeSlice_at shardCode_ok (i := 327) rfl

theorem code_6472 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6472]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5015, some 5016], srcs := [PTX.Opnd.reg 9584] } } :=
  codeSlice_at shardCode_ok (i := 328) rfl

theorem code_6473 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6473]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5017, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5016, PTX.Opnd.reg 5015] } } :=
  codeSlice_at shardCode_ok (i := 329) rfl

theorem code_6474 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6474]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8597],
          srcs := [PTX.Opnd.reg 5014, PTX.Opnd.reg 5017] } } :=
  codeSlice_at shardCode_ok (i := 330) rfl

theorem code_6475 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6475]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5018, some 5019], srcs := [PTX.Opnd.reg 9581] } } :=
  codeSlice_at shardCode_ok (i := 331) rfl

theorem code_6476 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6476]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5020, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5019, PTX.Opnd.reg 5018] } } :=
  codeSlice_at shardCode_ok (i := 332) rfl

theorem code_6477 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6477]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5021, some 5022], srcs := [PTX.Opnd.reg 9582] } } :=
  codeSlice_at shardCode_ok (i := 333) rfl

theorem code_6478 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6478]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5023, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5022, PTX.Opnd.reg 5021] } } :=
  codeSlice_at shardCode_ok (i := 334) rfl

theorem code_6479 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6479]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8598],
          srcs := [PTX.Opnd.reg 5020, PTX.Opnd.reg 5023] } } :=
  codeSlice_at shardCode_ok (i := 335) rfl

theorem code_6480 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6480]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5024, some 5025], srcs := [PTX.Opnd.reg 9579] } } :=
  codeSlice_at shardCode_ok (i := 336) rfl

theorem code_6481 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6481]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5026, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5025, PTX.Opnd.reg 5024] } } :=
  codeSlice_at shardCode_ok (i := 337) rfl

theorem code_6482 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6482]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5027, some 5028], srcs := [PTX.Opnd.reg 9580] } } :=
  codeSlice_at shardCode_ok (i := 338) rfl

theorem code_6483 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6483]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5029, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5028, PTX.Opnd.reg 5027] } } :=
  codeSlice_at shardCode_ok (i := 339) rfl

theorem code_6484 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6484]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8599],
          srcs := [PTX.Opnd.reg 5026, PTX.Opnd.reg 5029] } } :=
  codeSlice_at shardCode_ok (i := 340) rfl

theorem code_6485 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6485]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5030, some 5031], srcs := [PTX.Opnd.reg 9577] } } :=
  codeSlice_at shardCode_ok (i := 341) rfl

theorem code_6486 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6486]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5032, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5031, PTX.Opnd.reg 5030] } } :=
  codeSlice_at shardCode_ok (i := 342) rfl

theorem code_6487 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6487]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5033, some 5034], srcs := [PTX.Opnd.reg 9578] } } :=
  codeSlice_at shardCode_ok (i := 343) rfl

theorem code_6488 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6488]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5035, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5034, PTX.Opnd.reg 5033] } } :=
  codeSlice_at shardCode_ok (i := 344) rfl

theorem code_6489 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6489]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8600],
          srcs := [PTX.Opnd.reg 5032, PTX.Opnd.reg 5035] } } :=
  codeSlice_at shardCode_ok (i := 345) rfl

theorem code_6490 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6490]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5036, some 5037], srcs := [PTX.Opnd.reg 9575] } } :=
  codeSlice_at shardCode_ok (i := 346) rfl

theorem code_6491 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6491]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5038, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5037, PTX.Opnd.reg 5036] } } :=
  codeSlice_at shardCode_ok (i := 347) rfl

theorem code_6492 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6492]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5039, some 5040], srcs := [PTX.Opnd.reg 9576] } } :=
  codeSlice_at shardCode_ok (i := 348) rfl

theorem code_6493 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6493]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5041, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5040, PTX.Opnd.reg 5039] } } :=
  codeSlice_at shardCode_ok (i := 349) rfl

theorem code_6494 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6494]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8601],
          srcs := [PTX.Opnd.reg 5038, PTX.Opnd.reg 5041] } } :=
  codeSlice_at shardCode_ok (i := 350) rfl

theorem code_6495 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6495]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5042, some 5043], srcs := [PTX.Opnd.reg 9573] } } :=
  codeSlice_at shardCode_ok (i := 351) rfl

theorem code_6496 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6496]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5044, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5043, PTX.Opnd.reg 5042] } } :=
  codeSlice_at shardCode_ok (i := 352) rfl

theorem code_6497 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6497]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5045, some 5046], srcs := [PTX.Opnd.reg 9574] } } :=
  codeSlice_at shardCode_ok (i := 353) rfl

theorem code_6498 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6498]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5047, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5046, PTX.Opnd.reg 5045] } } :=
  codeSlice_at shardCode_ok (i := 354) rfl

theorem code_6499 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6499]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8602],
          srcs := [PTX.Opnd.reg 5044, PTX.Opnd.reg 5047] } } :=
  codeSlice_at shardCode_ok (i := 355) rfl

theorem code_6500 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6500]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5048, some 5049], srcs := [PTX.Opnd.reg 8602] } } :=
  codeSlice_at shardCode_ok (i := 356) rfl

theorem code_6501 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6501]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5050, some 5051], srcs := [PTX.Opnd.reg 8601] } } :=
  codeSlice_at shardCode_ok (i := 357) rfl

theorem code_6502 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6502]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5052, some 5053], srcs := [PTX.Opnd.reg 8600] } } :=
  codeSlice_at shardCode_ok (i := 358) rfl

theorem code_6503 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6503]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5054, some 5055], srcs := [PTX.Opnd.reg 8599] } } :=
  codeSlice_at shardCode_ok (i := 359) rfl

theorem code_6504 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6504]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5056, some 5057], srcs := [PTX.Opnd.reg 8598] } } :=
  codeSlice_at shardCode_ok (i := 360) rfl

theorem code_6505 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6505]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5058, some 5059], srcs := [PTX.Opnd.reg 8597] } } :=
  codeSlice_at shardCode_ok (i := 361) rfl

theorem code_6506 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6506]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5060, some 5061], srcs := [PTX.Opnd.reg 8596] } } :=
  codeSlice_at shardCode_ok (i := 362) rfl

theorem code_6507 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6507]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5062, some 5063], srcs := [PTX.Opnd.reg 8595] } } :=
  codeSlice_at shardCode_ok (i := 363) rfl

theorem code_6508 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6508]? = some
    { guard := none,
      op := PTX.Op.tcSt 4821 [PTX.Opnd.reg 5048, PTX.Opnd.reg 5049, PTX.Opnd.reg 5050, PTX.Opnd.reg
          5051, PTX.Opnd.reg 5052, PTX.Opnd.reg 5053, PTX.Opnd.reg 5054, PTX.Opnd.reg 5055,
          PTX.Opnd.reg 5056, PTX.Opnd.reg 5057, PTX.Opnd.reg 5058, PTX.Opnd.reg 5059, PTX.Opnd.reg
          5060, PTX.Opnd.reg 5061, PTX.Opnd.reg 5062, PTX.Opnd.reg 5063]
        (PTX.TcShape.s32x32b) } :=
  codeSlice_at shardCode_ok (i := 364) rfl

theorem code_6509 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6509]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5064, some 5065], srcs := [PTX.Opnd.reg 8594] } } :=
  codeSlice_at shardCode_ok (i := 365) rfl

theorem code_6510 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6510]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5066, some 5067], srcs := [PTX.Opnd.reg 8593] } } :=
  codeSlice_at shardCode_ok (i := 366) rfl

theorem code_6511 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6511]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5068, some 5069], srcs := [PTX.Opnd.reg 8592] } } :=
  codeSlice_at shardCode_ok (i := 367) rfl

theorem code_6512 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6512]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5070, some 5071], srcs := [PTX.Opnd.reg 8591] } } :=
  codeSlice_at shardCode_ok (i := 368) rfl

theorem code_6513 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6513]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5072, some 5073], srcs := [PTX.Opnd.reg 8590] } } :=
  codeSlice_at shardCode_ok (i := 369) rfl

theorem code_6514 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6514]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5074, some 5075], srcs := [PTX.Opnd.reg 8589] } } :=
  codeSlice_at shardCode_ok (i := 370) rfl

theorem code_6515 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6515]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5076, some 5077], srcs := [PTX.Opnd.reg 8588] } } :=
  codeSlice_at shardCode_ok (i := 371) rfl

theorem code_6516 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6516]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5078, some 5079], srcs := [PTX.Opnd.reg 8587] } } :=
  codeSlice_at shardCode_ok (i := 372) rfl

theorem code_6517 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6517]? = some
    { guard := none,
      op := PTX.Op.tcSt 4824 [PTX.Opnd.reg 5064, PTX.Opnd.reg 5065, PTX.Opnd.reg 5066, PTX.Opnd.reg
          5067, PTX.Opnd.reg 5068, PTX.Opnd.reg 5069, PTX.Opnd.reg 5070, PTX.Opnd.reg 5071,
          PTX.Opnd.reg 5072, PTX.Opnd.reg 5073, PTX.Opnd.reg 5074, PTX.Opnd.reg 5075, PTX.Opnd.reg
          5076, PTX.Opnd.reg 5077, PTX.Opnd.reg 5078, PTX.Opnd.reg 5079]
        (PTX.TcShape.s32x32b) } :=
  codeSlice_at shardCode_ok (i := 373) rfl

theorem code_6518 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6518]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5080, some 5081], srcs := [PTX.Opnd.reg 8586] } } :=
  codeSlice_at shardCode_ok (i := 374) rfl

theorem code_6519 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6519]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5082, some 5083], srcs := [PTX.Opnd.reg 8585] } } :=
  codeSlice_at shardCode_ok (i := 375) rfl

theorem code_6520 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6520]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5084, some 5085], srcs := [PTX.Opnd.reg 8584] } } :=
  codeSlice_at shardCode_ok (i := 376) rfl

theorem code_6521 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6521]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5086, some 5087], srcs := [PTX.Opnd.reg 8583] } } :=
  codeSlice_at shardCode_ok (i := 377) rfl

theorem code_6522 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6522]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5088, some 5089], srcs := [PTX.Opnd.reg 8582] } } :=
  codeSlice_at shardCode_ok (i := 378) rfl

theorem code_6523 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6523]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5090, some 5091], srcs := [PTX.Opnd.reg 8581] } } :=
  codeSlice_at shardCode_ok (i := 379) rfl

theorem code_6524 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6524]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5092, some 5093], srcs := [PTX.Opnd.reg 8580] } } :=
  codeSlice_at shardCode_ok (i := 380) rfl

theorem code_6525 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6525]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5094, some 5095], srcs := [PTX.Opnd.reg 8579] } } :=
  codeSlice_at shardCode_ok (i := 381) rfl

theorem code_6526 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6526]? = some
    { guard := none,
      op := PTX.Op.tcSt 4823 [PTX.Opnd.reg 5080, PTX.Opnd.reg 5081, PTX.Opnd.reg 5082, PTX.Opnd.reg
          5083, PTX.Opnd.reg 5084, PTX.Opnd.reg 5085, PTX.Opnd.reg 5086, PTX.Opnd.reg 5087,
          PTX.Opnd.reg 5088, PTX.Opnd.reg 5089, PTX.Opnd.reg 5090, PTX.Opnd.reg 5091, PTX.Opnd.reg
          5092, PTX.Opnd.reg 5093, PTX.Opnd.reg 5094, PTX.Opnd.reg 5095]
        (PTX.TcShape.s32x32b) } :=
  codeSlice_at shardCode_ok (i := 382) rfl

theorem code_6527 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6527]? = some
    { guard := none, op := PTX.Op.tcWaitSt } :=
  codeSlice_at shardCode_ok (i := 383) rfl

theorem code_6528 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6528]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 1052],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 637] } } :=
  codeSlice_at shardCode_ok (i := 384) rfl

theorem code_6529 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6529]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 16,
          sat := false, dsts := [some 5096], srcs := [PTX.Opnd.reg 1052, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 385) rfl

theorem code_6530 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6530]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5097], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 5096] } } :=
  codeSlice_at shardCode_ok (i := 386) rfl

theorem code_6531 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6531]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5098],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 387) rfl

theorem code_6532 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6532]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 5097 96 (PTX.Opnd.imm 0) (PTX.Opnd.reg 5098) false true
        (PTX.MbarScope.cta) (some 8603) } :=
  codeSlice_at shardCode_ok (i := 388) rfl

theorem code_6533 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6533]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5099, some 5100], srcs := [PTX.Opnd.reg 8578] } } :=
  codeSlice_at shardCode_ok (i := 389) rfl

theorem code_6534 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6534]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5101, some 5102], srcs := [PTX.Opnd.reg 8577] } } :=
  codeSlice_at shardCode_ok (i := 390) rfl

theorem code_6535 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6535]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5103, some 5104], srcs := [PTX.Opnd.reg 8576] } } :=
  codeSlice_at shardCode_ok (i := 391) rfl

theorem code_6536 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6536]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5105, some 5106], srcs := [PTX.Opnd.reg 8575] } } :=
  codeSlice_at shardCode_ok (i := 392) rfl

theorem code_6537 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6537]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5107, some 5108], srcs := [PTX.Opnd.reg 8574] } } :=
  codeSlice_at shardCode_ok (i := 393) rfl

theorem code_6538 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6538]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5109, some 5110], srcs := [PTX.Opnd.reg 8573] } } :=
  codeSlice_at shardCode_ok (i := 394) rfl

theorem code_6539 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6539]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5111, some 5112], srcs := [PTX.Opnd.reg 8572] } } :=
  codeSlice_at shardCode_ok (i := 395) rfl

theorem code_6540 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6540]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5113, some 5114], srcs := [PTX.Opnd.reg 8571] } } :=
  codeSlice_at shardCode_ok (i := 396) rfl

theorem code_6541 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6541]? = some
    { guard := none,
      op := PTX.Op.tcSt 4822 [PTX.Opnd.reg 5099, PTX.Opnd.reg 5100, PTX.Opnd.reg 5101, PTX.Opnd.reg
          5102, PTX.Opnd.reg 5103, PTX.Opnd.reg 5104, PTX.Opnd.reg 5105, PTX.Opnd.reg 5106,
          PTX.Opnd.reg 5107, PTX.Opnd.reg 5108, PTX.Opnd.reg 5109, PTX.Opnd.reg 5110, PTX.Opnd.reg
          5111, PTX.Opnd.reg 5112, PTX.Opnd.reg 5113, PTX.Opnd.reg 5114]
        (PTX.TcShape.s32x32b) } :=
  codeSlice_at shardCode_ok (i := 397) rfl

theorem code_6542 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6542]? = some
    { guard := none, op := PTX.Op.tcWaitSt } :=
  codeSlice_at shardCode_ok (i := 398) rfl

theorem code_6543 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6543]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.barWarp, ty := none, dsts := [], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 399) rfl

theorem code_6544 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6544]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 5115, some 638], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 400) (by kernel_rfl)

theorem code_6545 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6545]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 639],
          srcs := [PTX.Opnd.reg 638] } } :=
  codeSlice_at shardCode_ok (i := 401) (by kernel_rfl)

theorem code_6546 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6546]? = some
    { guard := some (639, false), op := PTX.Op.bra 6553 false } :=
  codeSlice_at shardCode_ok (i := 402) (by kernel_rfl)

theorem code_6547 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6547]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 640], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 403) (by kernel_rfl)

theorem code_6548 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6548]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 1053],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 640] } } :=
  codeSlice_at shardCode_ok (i := 404) (by kernel_rfl)

theorem code_6549 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6549]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 16,
          sat := false, dsts := [some 5116], srcs := [PTX.Opnd.reg 1053, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 405) (by kernel_rfl)

theorem code_6550 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6550]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5117], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 5116] } } :=
  codeSlice_at shardCode_ok (i := 406) (by kernel_rfl)

theorem code_6551 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6551]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5118],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 407) (by kernel_rfl)

theorem code_6552 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6552]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 5117 112 (PTX.Opnd.imm 0) (PTX.Opnd.reg 5118) false true
        (PTX.MbarScope.cta) (some 8604) } :=
  codeSlice_at shardCode_ok (i := 408) (by kernel_rfl)

theorem code_6553 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6553]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 641], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 409) (by kernel_rfl)

theorem code_6554 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6554]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 1054],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 641] } } :=
  codeSlice_at shardCode_ok (i := 410) (by kernel_rfl)

theorem code_6555 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6555]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 16,
          sat := false, dsts := [some 5120], srcs := [PTX.Opnd.reg 1054, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 411) (by kernel_rfl)

theorem code_6556 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6556]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5121], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 5120] } } :=
  codeSlice_at shardCode_ok (i := 412) (by kernel_rfl)

theorem code_6557 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6557]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5119], srcs := [PTX.Opnd.reg 5121, PTX.Opnd.imm 192] } } :=
  codeSlice_at shardCode_ok (i := 413) (by kernel_rfl)

theorem code_6558 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6558]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9820 5119 0 (PTX.Opnd.reg 7258) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 414) (by kernel_rfl)

theorem code_6559 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6559]? = some
    { guard := some (9820, false), op := PTX.Op.bra 6561 true } :=
  codeSlice_at shardCode_ok (i := 415) (by kernel_rfl)

theorem code_6560 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6560]? = some
    { guard := none, op := PTX.Op.bra 6558 true } :=
  codeSlice_at shardCode_ok (i := 416) (by kernel_rfl)

theorem code_6561 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6561]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5122], srcs := [PTX.Opnd.reg 7257, PTX.Opnd.reg 1362] } } :=
  codeSlice_at shardCode_ok (i := 417) (by kernel_rfl)

theorem code_6562 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6562]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5123],
          srcs := [PTX.Opnd.f32imm 0] } } :=
  codeSlice_at shardCode_ok (i := 418) (by kernel_rfl)

theorem code_6563 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6563]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8605],
          srcs := [PTX.Opnd.reg 5122, PTX.Opnd.reg 5123] } } :=
  codeSlice_at shardCode_ok (i := 419) (by kernel_rfl)

theorem code_6564 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6564]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8606],
          srcs := [PTX.Opnd.reg 8605, PTX.Opnd.reg 9573] } } :=
  codeSlice_at shardCode_ok (i := 420) (by kernel_rfl)

theorem code_6565 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6565]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8607],
          srcs := [PTX.Opnd.reg 8606, PTX.Opnd.reg 9577] } } :=
  codeSlice_at shardCode_ok (i := 421) (by kernel_rfl)

theorem code_6566 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6566]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8608],
          srcs := [PTX.Opnd.reg 9574, PTX.Opnd.reg 9578] } } :=
  codeSlice_at shardCode_ok (i := 422) (by kernel_rfl)

theorem code_6567 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6567]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8609],
          srcs := [PTX.Opnd.reg 9575, PTX.Opnd.reg 9579] } } :=
  codeSlice_at shardCode_ok (i := 423) (by kernel_rfl)

theorem code_6568 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6568]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8610],
          srcs := [PTX.Opnd.reg 9576, PTX.Opnd.reg 9580] } } :=
  codeSlice_at shardCode_ok (i := 424) (by kernel_rfl)

theorem code_6569 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6569]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8611],
          srcs := [PTX.Opnd.reg 8607, PTX.Opnd.reg 9581] } } :=
  codeSlice_at shardCode_ok (i := 425) (by kernel_rfl)

theorem code_6570 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6570]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8612],
          srcs := [PTX.Opnd.reg 8608, PTX.Opnd.reg 9582] } } :=
  codeSlice_at shardCode_ok (i := 426) (by kernel_rfl)

theorem code_6571 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6571]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8613],
          srcs := [PTX.Opnd.reg 8609, PTX.Opnd.reg 9583] } } :=
  codeSlice_at shardCode_ok (i := 427) (by kernel_rfl)

theorem code_6572 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6572]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8614],
          srcs := [PTX.Opnd.reg 8610, PTX.Opnd.reg 9584] } } :=
  codeSlice_at shardCode_ok (i := 428) (by kernel_rfl)

theorem code_6573 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6573]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8615],
          srcs := [PTX.Opnd.reg 8611, PTX.Opnd.reg 9585] } } :=
  codeSlice_at shardCode_ok (i := 429) (by kernel_rfl)

theorem code_6574 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6574]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8616],
          srcs := [PTX.Opnd.reg 8612, PTX.Opnd.reg 9586] } } :=
  codeSlice_at shardCode_ok (i := 430) (by kernel_rfl)

theorem code_6575 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6575]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8617],
          srcs := [PTX.Opnd.reg 8613, PTX.Opnd.reg 9587] } } :=
  codeSlice_at shardCode_ok (i := 431) (by kernel_rfl)

theorem code_6576 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6576]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8618],
          srcs := [PTX.Opnd.reg 8614, PTX.Opnd.reg 9588] } } :=
  codeSlice_at shardCode_ok (i := 432) (by kernel_rfl)

theorem code_6577 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6577]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8619],
          srcs := [PTX.Opnd.reg 8615, PTX.Opnd.reg 9589] } } :=
  codeSlice_at shardCode_ok (i := 433) (by kernel_rfl)

theorem code_6578 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6578]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8620],
          srcs := [PTX.Opnd.reg 8616, PTX.Opnd.reg 9590] } } :=
  codeSlice_at shardCode_ok (i := 434) (by kernel_rfl)

theorem code_6579 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6579]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8621],
          srcs := [PTX.Opnd.reg 8617, PTX.Opnd.reg 9591] } } :=
  codeSlice_at shardCode_ok (i := 435) (by kernel_rfl)

theorem code_6580 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6580]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8622],
          srcs := [PTX.Opnd.reg 8618, PTX.Opnd.reg 9592] } } :=
  codeSlice_at shardCode_ok (i := 436) (by kernel_rfl)

theorem code_6581 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6581]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8623],
          srcs := [PTX.Opnd.reg 8619, PTX.Opnd.reg 9593] } } :=
  codeSlice_at shardCode_ok (i := 437) (by kernel_rfl)

theorem code_6582 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6582]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8624],
          srcs := [PTX.Opnd.reg 8620, PTX.Opnd.reg 9594] } } :=
  codeSlice_at shardCode_ok (i := 438) (by kernel_rfl)

theorem code_6583 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6583]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8625],
          srcs := [PTX.Opnd.reg 8621, PTX.Opnd.reg 9595] } } :=
  codeSlice_at shardCode_ok (i := 439) (by kernel_rfl)

theorem code_6584 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6584]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8626],
          srcs := [PTX.Opnd.reg 8622, PTX.Opnd.reg 9596] } } :=
  codeSlice_at shardCode_ok (i := 440) (by kernel_rfl)

theorem code_6585 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6585]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8627],
          srcs := [PTX.Opnd.reg 8623, PTX.Opnd.reg 9597] } } :=
  codeSlice_at shardCode_ok (i := 441) (by kernel_rfl)

theorem code_6586 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6586]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8628],
          srcs := [PTX.Opnd.reg 8624, PTX.Opnd.reg 9598] } } :=
  codeSlice_at shardCode_ok (i := 442) (by kernel_rfl)

theorem code_6587 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6587]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8629],
          srcs := [PTX.Opnd.reg 8625, PTX.Opnd.reg 9599] } } :=
  codeSlice_at shardCode_ok (i := 443) (by kernel_rfl)

theorem code_6588 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6588]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8630],
          srcs := [PTX.Opnd.reg 8626, PTX.Opnd.reg 9600] } } :=
  codeSlice_at shardCode_ok (i := 444) (by kernel_rfl)

theorem code_6589 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6589]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8631],
          srcs := [PTX.Opnd.reg 8627, PTX.Opnd.reg 9601] } } :=
  codeSlice_at shardCode_ok (i := 445) (by kernel_rfl)

theorem code_6590 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6590]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8632],
          srcs := [PTX.Opnd.reg 8628, PTX.Opnd.reg 9602] } } :=
  codeSlice_at shardCode_ok (i := 446) (by kernel_rfl)

theorem code_6591 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6591]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8633],
          srcs := [PTX.Opnd.reg 8629, PTX.Opnd.reg 9603] } } :=
  codeSlice_at shardCode_ok (i := 447) (by kernel_rfl)

theorem code_6592 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6592]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8634],
          srcs := [PTX.Opnd.reg 8630, PTX.Opnd.reg 9604] } } :=
  codeSlice_at shardCode_ok (i := 448) (by kernel_rfl)

theorem code_6593 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6593]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8635],
          srcs := [PTX.Opnd.reg 8631, PTX.Opnd.reg 9541] } } :=
  codeSlice_at shardCode_ok (i := 449) (by kernel_rfl)

theorem code_6594 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6594]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8636],
          srcs := [PTX.Opnd.reg 8632, PTX.Opnd.reg 9542] } } :=
  codeSlice_at shardCode_ok (i := 450) (by kernel_rfl)

theorem code_6595 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6595]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8637],
          srcs := [PTX.Opnd.reg 8633, PTX.Opnd.reg 9543] } } :=
  codeSlice_at shardCode_ok (i := 451) (by kernel_rfl)

theorem code_6596 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6596]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8638],
          srcs := [PTX.Opnd.reg 8634, PTX.Opnd.reg 9544] } } :=
  codeSlice_at shardCode_ok (i := 452) (by kernel_rfl)

theorem code_6597 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6597]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8639],
          srcs := [PTX.Opnd.reg 8635, PTX.Opnd.reg 9545] } } :=
  codeSlice_at shardCode_ok (i := 453) (by kernel_rfl)

theorem code_6598 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6598]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8640],
          srcs := [PTX.Opnd.reg 8636, PTX.Opnd.reg 9546] } } :=
  codeSlice_at shardCode_ok (i := 454) (by kernel_rfl)

theorem code_6599 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6599]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8641],
          srcs := [PTX.Opnd.reg 8637, PTX.Opnd.reg 9547] } } :=
  codeSlice_at shardCode_ok (i := 455) (by kernel_rfl)

theorem code_6600 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6600]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8642],
          srcs := [PTX.Opnd.reg 8638, PTX.Opnd.reg 9548] } } :=
  codeSlice_at shardCode_ok (i := 456) (by kernel_rfl)

theorem code_6601 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6601]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8643],
          srcs := [PTX.Opnd.reg 8639, PTX.Opnd.reg 9549] } } :=
  codeSlice_at shardCode_ok (i := 457) (by kernel_rfl)

theorem code_6602 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6602]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8644],
          srcs := [PTX.Opnd.reg 8640, PTX.Opnd.reg 9550] } } :=
  codeSlice_at shardCode_ok (i := 458) (by kernel_rfl)

theorem code_6603 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6603]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8645],
          srcs := [PTX.Opnd.reg 8641, PTX.Opnd.reg 9551] } } :=
  codeSlice_at shardCode_ok (i := 459) (by kernel_rfl)

theorem code_6604 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6604]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8646],
          srcs := [PTX.Opnd.reg 8642, PTX.Opnd.reg 9552] } } :=
  codeSlice_at shardCode_ok (i := 460) (by kernel_rfl)

theorem code_6605 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6605]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8647],
          srcs := [PTX.Opnd.reg 8643, PTX.Opnd.reg 9553] } } :=
  codeSlice_at shardCode_ok (i := 461) (by kernel_rfl)

theorem code_6606 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6606]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8648],
          srcs := [PTX.Opnd.reg 8644, PTX.Opnd.reg 9554] } } :=
  codeSlice_at shardCode_ok (i := 462) (by kernel_rfl)

theorem code_6607 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6607]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8649],
          srcs := [PTX.Opnd.reg 8645, PTX.Opnd.reg 9555] } } :=
  codeSlice_at shardCode_ok (i := 463) (by kernel_rfl)

theorem code_6608 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6608]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8650],
          srcs := [PTX.Opnd.reg 4905, PTX.Opnd.reg 7252] } } :=
  codeSlice_at shardCode_ok (i := 464) (by kernel_rfl)

theorem code_6609 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6609]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8651],
          srcs := [PTX.Opnd.reg 8646, PTX.Opnd.reg 8650] } } :=
  codeSlice_at shardCode_ok (i := 465) (by kernel_rfl)

theorem code_6610 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6610]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8652],
          srcs := [PTX.Opnd.reg 4827, PTX.Opnd.reg 4828] } } :=
  codeSlice_at shardCode_ok (i := 466) (by kernel_rfl)

theorem code_6611 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6611]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8653],
          srcs := [PTX.Opnd.reg 8647, PTX.Opnd.reg 8652] } } :=
  codeSlice_at shardCode_ok (i := 467) (by kernel_rfl)

theorem code_6612 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6612]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8654],
          srcs := [PTX.Opnd.reg 4831, PTX.Opnd.reg 4832] } } :=
  codeSlice_at shardCode_ok (i := 468) (by kernel_rfl)

theorem code_6613 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6613]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8655],
          srcs := [PTX.Opnd.reg 8648, PTX.Opnd.reg 8654] } } :=
  codeSlice_at shardCode_ok (i := 469) (by kernel_rfl)

theorem code_6614 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6614]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8656],
          srcs := [PTX.Opnd.reg 4835, PTX.Opnd.reg 4836] } } :=
  codeSlice_at shardCode_ok (i := 470) (by kernel_rfl)

theorem code_6615 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6615]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8657],
          srcs := [PTX.Opnd.reg 8649, PTX.Opnd.reg 8656] } } :=
  codeSlice_at shardCode_ok (i := 471) (by kernel_rfl)

theorem code_6616 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6616]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8658],
          srcs := [PTX.Opnd.reg 4839, PTX.Opnd.reg 4840] } } :=
  codeSlice_at shardCode_ok (i := 472) (by kernel_rfl)

theorem code_6617 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6617]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8659],
          srcs := [PTX.Opnd.reg 8651, PTX.Opnd.reg 8658] } } :=
  codeSlice_at shardCode_ok (i := 473) (by kernel_rfl)

theorem code_6618 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6618]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8660],
          srcs := [PTX.Opnd.reg 4843, PTX.Opnd.reg 4844] } } :=
  codeSlice_at shardCode_ok (i := 474) (by kernel_rfl)

theorem code_6619 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6619]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8661],
          srcs := [PTX.Opnd.reg 8653, PTX.Opnd.reg 8660] } } :=
  codeSlice_at shardCode_ok (i := 475) (by kernel_rfl)

theorem code_6620 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6620]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8662],
          srcs := [PTX.Opnd.reg 4847, PTX.Opnd.reg 4848] } } :=
  codeSlice_at shardCode_ok (i := 476) (by kernel_rfl)

theorem code_6621 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6621]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8663],
          srcs := [PTX.Opnd.reg 8655, PTX.Opnd.reg 8662] } } :=
  codeSlice_at shardCode_ok (i := 477) (by kernel_rfl)

theorem code_6622 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6622]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8664],
          srcs := [PTX.Opnd.reg 4851, PTX.Opnd.reg 4852] } } :=
  codeSlice_at shardCode_ok (i := 478) (by kernel_rfl)

theorem code_6623 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6623]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8665],
          srcs := [PTX.Opnd.reg 8657, PTX.Opnd.reg 8664] } } :=
  codeSlice_at shardCode_ok (i := 479) (by kernel_rfl)

theorem code_6624 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6624]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8666],
          srcs := [PTX.Opnd.reg 4855, PTX.Opnd.reg 4856] } } :=
  codeSlice_at shardCode_ok (i := 480) (by kernel_rfl)

theorem code_6625 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6625]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8667],
          srcs := [PTX.Opnd.reg 8659, PTX.Opnd.reg 8666] } } :=
  codeSlice_at shardCode_ok (i := 481) (by kernel_rfl)

theorem code_6626 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6626]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8668],
          srcs := [PTX.Opnd.reg 4859, PTX.Opnd.reg 4860] } } :=
  codeSlice_at shardCode_ok (i := 482) (by kernel_rfl)

theorem code_6627 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6627]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8669],
          srcs := [PTX.Opnd.reg 8661, PTX.Opnd.reg 8668] } } :=
  codeSlice_at shardCode_ok (i := 483) (by kernel_rfl)

theorem code_6628 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6628]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8670],
          srcs := [PTX.Opnd.reg 4863, PTX.Opnd.reg 4864] } } :=
  codeSlice_at shardCode_ok (i := 484) (by kernel_rfl)

theorem code_6629 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6629]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8671],
          srcs := [PTX.Opnd.reg 8663, PTX.Opnd.reg 8670] } } :=
  codeSlice_at shardCode_ok (i := 485) (by kernel_rfl)

theorem code_6630 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6630]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8672],
          srcs := [PTX.Opnd.reg 4867, PTX.Opnd.reg 4868] } } :=
  codeSlice_at shardCode_ok (i := 486) (by kernel_rfl)

theorem code_6631 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6631]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8673],
          srcs := [PTX.Opnd.reg 8665, PTX.Opnd.reg 8672] } } :=
  codeSlice_at shardCode_ok (i := 487) (by kernel_rfl)

theorem code_6632 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6632]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8674],
          srcs := [PTX.Opnd.reg 4871, PTX.Opnd.reg 4872] } } :=
  codeSlice_at shardCode_ok (i := 488) (by kernel_rfl)

theorem code_6633 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6633]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8675],
          srcs := [PTX.Opnd.reg 8667, PTX.Opnd.reg 8674] } } :=
  codeSlice_at shardCode_ok (i := 489) (by kernel_rfl)

theorem code_6634 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6634]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8676],
          srcs := [PTX.Opnd.reg 4875, PTX.Opnd.reg 4876] } } :=
  codeSlice_at shardCode_ok (i := 490) (by kernel_rfl)

theorem code_6635 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6635]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8677],
          srcs := [PTX.Opnd.reg 8669, PTX.Opnd.reg 8676] } } :=
  codeSlice_at shardCode_ok (i := 491) (by kernel_rfl)

theorem code_6636 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6636]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8678],
          srcs := [PTX.Opnd.reg 4879, PTX.Opnd.reg 4880] } } :=
  codeSlice_at shardCode_ok (i := 492) (by kernel_rfl)

theorem code_6637 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6637]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8679],
          srcs := [PTX.Opnd.reg 8671, PTX.Opnd.reg 8678] } } :=
  codeSlice_at shardCode_ok (i := 493) (by kernel_rfl)

theorem code_6638 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6638]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8680],
          srcs := [PTX.Opnd.reg 4883, PTX.Opnd.reg 4884] } } :=
  codeSlice_at shardCode_ok (i := 494) (by kernel_rfl)

theorem code_6639 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6639]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8681],
          srcs := [PTX.Opnd.reg 8673, PTX.Opnd.reg 8680] } } :=
  codeSlice_at shardCode_ok (i := 495) (by kernel_rfl)

theorem code_6640 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6640]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8682],
          srcs := [PTX.Opnd.reg 4887, PTX.Opnd.reg 4888] } } :=
  codeSlice_at shardCode_ok (i := 496) (by kernel_rfl)

theorem code_6641 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6641]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8683],
          srcs := [PTX.Opnd.reg 8675, PTX.Opnd.reg 8682] } } :=
  codeSlice_at shardCode_ok (i := 497) (by kernel_rfl)

theorem code_6642 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6642]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8684],
          srcs := [PTX.Opnd.reg 8677, PTX.Opnd.reg 8679] } } :=
  codeSlice_at shardCode_ok (i := 498) (by kernel_rfl)

theorem code_6643 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6643]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8685],
          srcs := [PTX.Opnd.reg 8681, PTX.Opnd.reg 8683] } } :=
  codeSlice_at shardCode_ok (i := 499) (by kernel_rfl)

theorem code_6644 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6644]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8686],
          srcs := [PTX.Opnd.reg 8684, PTX.Opnd.reg 8685] } } :=
  codeSlice_at shardCode_ok (i := 500) (by kernel_rfl)

theorem code_6645 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6645]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5124, some 5125], srcs := [PTX.Opnd.reg 8686] } } :=
  codeSlice_at shardCode_ok (i := 501) (by kernel_rfl)

theorem code_6646 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6646]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 7257], srcs := [PTX.Opnd.reg 5124, PTX.Opnd.reg 5125] } } :=
  codeSlice_at shardCode_ok (i := 502) (by kernel_rfl)

theorem code_6647 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6647]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7258], srcs := [PTX.Opnd.reg 7258, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 503) (by kernel_rfl)

theorem code_6648 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6648]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7250], srcs := [PTX.Opnd.reg 7250, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 504) (by kernel_rfl)

theorem code_6649 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6649]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7253], srcs := [PTX.Opnd.reg 7253, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 505) (by kernel_rfl)

theorem code_6650 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6650]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7248], srcs := [PTX.Opnd.reg 7248, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 506) (by kernel_rfl)

theorem code_6651 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6651]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 642],
          srcs := [PTX.Opnd.reg 7248, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 507) (by kernel_rfl)

theorem code_6652 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6652]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7251],
          srcs := [PTX.Opnd.reg 7256] } } :=
  codeSlice_at shardCode_ok (i := 508) (by kernel_rfl)

theorem code_6653 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6653]? = some
    { guard := some (642, false), op := PTX.Op.bra 5032 false } :=
  codeSlice_at shardCode_ok (i := 509) (by kernel_rfl)

theorem code_6654 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6654]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.min false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1491], srcs := [PTX.Opnd.reg 1229, PTX.Opnd.reg 1359] } } :=
  codeSlice_at shardCode_ok (i := 510) (by kernel_rfl)

theorem code_6655 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6655]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 643], srcs := [PTX.Opnd.reg 1491, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 511) (by kernel_rfl)

end PTX.Kernels.TmlFa4Fwd.Flow

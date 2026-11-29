-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Cert.Shard14

@[expose] public section

set_option linter.style.longLine false

namespace PTX.Kernels.TmlFa4Fwd.Flow
open PTX PTX.V5.Cert PTX.Kernels.TmlFa4Fwd.Proof.Shard14

theorem code_7168 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7168]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9841], srcs := [PTX.Opnd.reg 9840, PTX.Opnd.reg 9839] } } :=
  codeSlice_at shardCode_ok (i := 0) rfl

theorem code_7169 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7169]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5140],
          srcs := [PTX.Opnd.reg 9841] } } :=
  codeSlice_at shardCode_ok (i := 1) rfl

theorem code_7170 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7170]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9842],
          srcs := [PTX.Opnd.reg 5144] } } :=
  codeSlice_at shardCode_ok (i := 2) rfl

theorem code_7171 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7171]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9843],
          srcs := [PTX.Opnd.reg 5145] } } :=
  codeSlice_at shardCode_ok (i := 3) rfl

theorem code_7172 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7172]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9844], srcs := [PTX.Opnd.reg 9842, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 4) rfl

theorem code_7173 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7173]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9845], srcs := [PTX.Opnd.reg 9844, PTX.Opnd.reg 9843] } } :=
  codeSlice_at shardCode_ok (i := 5) rfl

theorem code_7174 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7174]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5143],
          srcs := [PTX.Opnd.reg 9845] } } :=
  codeSlice_at shardCode_ok (i := 6) rfl

theorem code_7175 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7175]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5675], srcs := [PTX.Opnd.reg 5582, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 7) rfl

theorem code_7176 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7176]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5676], srcs := [PTX.Opnd.reg 5583, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 8) rfl

theorem code_7177 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7177]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8791],
          srcs := [PTX.Opnd.reg 5675, PTX.Opnd.reg 5676] } } :=
  codeSlice_at shardCode_ok (i := 9) rfl

theorem code_7178 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7178]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8792],
          srcs := [PTX.Opnd.reg 8791, PTX.Opnd.reg 8766] } } :=
  codeSlice_at shardCode_ok (i := 10) rfl

theorem code_7179 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7179]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5147, some 5150], srcs := [PTX.Opnd.reg 8792] } } :=
  codeSlice_at shardCode_ok (i := 11) rfl

theorem code_7180 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7180]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8793],
          srcs := [PTX.Opnd.reg 8792, PTX.Opnd.reg 8766] } } :=
  codeSlice_at shardCode_ok (i := 12) rfl

theorem code_7181 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7181]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8794],
          srcs := [PTX.Opnd.reg 8791, PTX.Opnd.reg 8793] } } :=
  codeSlice_at shardCode_ok (i := 13) rfl

theorem code_7182 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7182]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8795],
          srcs := [PTX.Opnd.reg 8771, PTX.Opnd.reg 8794, PTX.Opnd.reg 8770] } } :=
  codeSlice_at shardCode_ok (i := 14) rfl

theorem code_7183 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7183]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8796],
          srcs := [PTX.Opnd.reg 8795, PTX.Opnd.reg 8794, PTX.Opnd.reg 8773] } } :=
  codeSlice_at shardCode_ok (i := 15) rfl

theorem code_7184 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7184]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8797],
          srcs := [PTX.Opnd.reg 8796, PTX.Opnd.reg 8794, PTX.Opnd.reg 8775] } } :=
  codeSlice_at shardCode_ok (i := 16) rfl

theorem code_7185 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7185]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5148, some 5151], srcs := [PTX.Opnd.reg 8797] } } :=
  codeSlice_at shardCode_ok (i := 17) rfl

theorem code_7186 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7186]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9846],
          srcs := [PTX.Opnd.reg 5147] } } :=
  codeSlice_at shardCode_ok (i := 18) rfl

theorem code_7187 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7187]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9847],
          srcs := [PTX.Opnd.reg 5148] } } :=
  codeSlice_at shardCode_ok (i := 19) rfl

theorem code_7188 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7188]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9848], srcs := [PTX.Opnd.reg 9846, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 20) rfl

theorem code_7189 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7189]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9849], srcs := [PTX.Opnd.reg 9848, PTX.Opnd.reg 9847] } } :=
  codeSlice_at shardCode_ok (i := 21) rfl

theorem code_7190 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7190]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5146],
          srcs := [PTX.Opnd.reg 9849] } } :=
  codeSlice_at shardCode_ok (i := 22) rfl

theorem code_7191 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7191]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9850],
          srcs := [PTX.Opnd.reg 5150] } } :=
  codeSlice_at shardCode_ok (i := 23) rfl

theorem code_7192 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7192]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9851],
          srcs := [PTX.Opnd.reg 5151] } } :=
  codeSlice_at shardCode_ok (i := 24) rfl

theorem code_7193 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7193]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9852], srcs := [PTX.Opnd.reg 9850, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 25) rfl

theorem code_7194 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7194]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9853], srcs := [PTX.Opnd.reg 9852, PTX.Opnd.reg 9851] } } :=
  codeSlice_at shardCode_ok (i := 26) rfl

theorem code_7195 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7195]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5149],
          srcs := [PTX.Opnd.reg 9853] } } :=
  codeSlice_at shardCode_ok (i := 27) rfl

theorem code_7196 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7196]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5677, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5137, PTX.Opnd.reg 5134] } } :=
  codeSlice_at shardCode_ok (i := 28) rfl

theorem code_7197 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7197]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5678, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5131, PTX.Opnd.reg 5128] } } :=
  codeSlice_at shardCode_ok (i := 29) rfl

theorem code_7198 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7198]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8798],
          srcs := [PTX.Opnd.reg 5678, PTX.Opnd.reg 5677] } } :=
  codeSlice_at shardCode_ok (i := 30) rfl

theorem code_7199 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7199]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5679, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5149, PTX.Opnd.reg 5146] } } :=
  codeSlice_at shardCode_ok (i := 31) rfl

theorem code_7200 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7200]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5680, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5143, PTX.Opnd.reg 5140] } } :=
  codeSlice_at shardCode_ok (i := 32) rfl

theorem code_7201 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7201]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8799],
          srcs := [PTX.Opnd.reg 5680, PTX.Opnd.reg 5679] } } :=
  codeSlice_at shardCode_ok (i := 33) rfl

theorem code_7202 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7202]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5681, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1528, PTX.Opnd.reg 1527] } } :=
  codeSlice_at shardCode_ok (i := 34) rfl

theorem code_7203 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7203]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5682, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1526, PTX.Opnd.reg 1525] } } :=
  codeSlice_at shardCode_ok (i := 35) rfl

theorem code_7204 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7204]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8800],
          srcs := [PTX.Opnd.reg 5682, PTX.Opnd.reg 5681] } } :=
  codeSlice_at shardCode_ok (i := 36) rfl

theorem code_7205 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7205]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5683, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1532, PTX.Opnd.reg 1531] } } :=
  codeSlice_at shardCode_ok (i := 37) rfl

theorem code_7206 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7206]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5684, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1530, PTX.Opnd.reg 1529] } } :=
  codeSlice_at shardCode_ok (i := 38) rfl

theorem code_7207 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7207]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8801],
          srcs := [PTX.Opnd.reg 5684, PTX.Opnd.reg 5683] } } :=
  codeSlice_at shardCode_ok (i := 39) rfl

theorem code_7208 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7208]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5685, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1536, PTX.Opnd.reg 1535] } } :=
  codeSlice_at shardCode_ok (i := 40) rfl

theorem code_7209 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7209]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5686, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1534, PTX.Opnd.reg 1533] } } :=
  codeSlice_at shardCode_ok (i := 41) rfl

theorem code_7210 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7210]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8802],
          srcs := [PTX.Opnd.reg 5686, PTX.Opnd.reg 5685] } } :=
  codeSlice_at shardCode_ok (i := 42) rfl

theorem code_7211 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7211]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5687, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1540, PTX.Opnd.reg 1539] } } :=
  codeSlice_at shardCode_ok (i := 43) rfl

theorem code_7212 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7212]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5688, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1538, PTX.Opnd.reg 1537] } } :=
  codeSlice_at shardCode_ok (i := 44) rfl

theorem code_7213 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7213]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8803],
          srcs := [PTX.Opnd.reg 5688, PTX.Opnd.reg 5687] } } :=
  codeSlice_at shardCode_ok (i := 45) rfl

theorem code_7214 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7214]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5689, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1544, PTX.Opnd.reg 1543] } } :=
  codeSlice_at shardCode_ok (i := 46) rfl

theorem code_7215 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7215]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5690, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1542, PTX.Opnd.reg 1541] } } :=
  codeSlice_at shardCode_ok (i := 47) rfl

theorem code_7216 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7216]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8804],
          srcs := [PTX.Opnd.reg 5690, PTX.Opnd.reg 5689] } } :=
  codeSlice_at shardCode_ok (i := 48) rfl

theorem code_7217 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7217]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5691, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1548, PTX.Opnd.reg 1547] } } :=
  codeSlice_at shardCode_ok (i := 49) rfl

theorem code_7218 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7218]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5692, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1546, PTX.Opnd.reg 1545] } } :=
  codeSlice_at shardCode_ok (i := 50) rfl

theorem code_7219 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7219]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8805],
          srcs := [PTX.Opnd.reg 5692, PTX.Opnd.reg 5691] } } :=
  codeSlice_at shardCode_ok (i := 51) rfl

theorem code_7220 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7220]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1549], srcs := [PTX.Opnd.reg 5584] } } :=
  codeSlice_at shardCode_ok (i := 52) rfl

theorem code_7221 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7221]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1550], srcs := [PTX.Opnd.reg 5585] } } :=
  codeSlice_at shardCode_ok (i := 53) rfl

theorem code_7222 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7222]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1551], srcs := [PTX.Opnd.reg 5586] } } :=
  codeSlice_at shardCode_ok (i := 54) rfl

theorem code_7223 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7223]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1552], srcs := [PTX.Opnd.reg 5587] } } :=
  codeSlice_at shardCode_ok (i := 55) rfl

theorem code_7224 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7224]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1553], srcs := [PTX.Opnd.reg 5588] } } :=
  codeSlice_at shardCode_ok (i := 56) rfl

theorem code_7225 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7225]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1554], srcs := [PTX.Opnd.reg 5589] } } :=
  codeSlice_at shardCode_ok (i := 57) rfl

theorem code_7226 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7226]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1555], srcs := [PTX.Opnd.reg 5590] } } :=
  codeSlice_at shardCode_ok (i := 58) rfl

theorem code_7227 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7227]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1556], srcs := [PTX.Opnd.reg 5591] } } :=
  codeSlice_at shardCode_ok (i := 59) rfl

theorem code_7228 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7228]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1557], srcs := [PTX.Opnd.reg 5592] } } :=
  codeSlice_at shardCode_ok (i := 60) rfl

theorem code_7229 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7229]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1558], srcs := [PTX.Opnd.reg 5593] } } :=
  codeSlice_at shardCode_ok (i := 61) rfl

theorem code_7230 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7230]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1559], srcs := [PTX.Opnd.reg 5594] } } :=
  codeSlice_at shardCode_ok (i := 62) rfl

theorem code_7231 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7231]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1560], srcs := [PTX.Opnd.reg 5595] } } :=
  codeSlice_at shardCode_ok (i := 63) rfl

theorem code_7232 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7232]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5693], srcs := [PTX.Opnd.reg 5596, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 64) rfl

theorem code_7233 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7233]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5694], srcs := [PTX.Opnd.reg 5597, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 65) rfl

theorem code_7234 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7234]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8806],
          srcs := [PTX.Opnd.reg 5693, PTX.Opnd.reg 5694] } } :=
  codeSlice_at shardCode_ok (i := 66) rfl

theorem code_7235 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7235]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8807],
          srcs := [PTX.Opnd.reg 8806, PTX.Opnd.reg 8766] } } :=
  codeSlice_at shardCode_ok (i := 67) rfl

theorem code_7236 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7236]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5153, some 5156], srcs := [PTX.Opnd.reg 8807] } } :=
  codeSlice_at shardCode_ok (i := 68) rfl

theorem code_7237 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7237]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8808],
          srcs := [PTX.Opnd.reg 8807, PTX.Opnd.reg 8766] } } :=
  codeSlice_at shardCode_ok (i := 69) rfl

theorem code_7238 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7238]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8809],
          srcs := [PTX.Opnd.reg 8806, PTX.Opnd.reg 8808] } } :=
  codeSlice_at shardCode_ok (i := 70) rfl

theorem code_7239 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7239]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8810],
          srcs := [PTX.Opnd.reg 8771, PTX.Opnd.reg 8809, PTX.Opnd.reg 8770] } } :=
  codeSlice_at shardCode_ok (i := 71) rfl

theorem code_7240 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7240]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8811],
          srcs := [PTX.Opnd.reg 8810, PTX.Opnd.reg 8809, PTX.Opnd.reg 8773] } } :=
  codeSlice_at shardCode_ok (i := 72) rfl

theorem code_7241 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7241]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8812],
          srcs := [PTX.Opnd.reg 8811, PTX.Opnd.reg 8809, PTX.Opnd.reg 8775] } } :=
  codeSlice_at shardCode_ok (i := 73) rfl

theorem code_7242 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7242]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5154, some 5157], srcs := [PTX.Opnd.reg 8812] } } :=
  codeSlice_at shardCode_ok (i := 74) rfl

theorem code_7243 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7243]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9854],
          srcs := [PTX.Opnd.reg 5153] } } :=
  codeSlice_at shardCode_ok (i := 75) rfl

theorem code_7244 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7244]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9855],
          srcs := [PTX.Opnd.reg 5154] } } :=
  codeSlice_at shardCode_ok (i := 76) rfl

theorem code_7245 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7245]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9856], srcs := [PTX.Opnd.reg 9854, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 77) rfl

theorem code_7246 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7246]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9857], srcs := [PTX.Opnd.reg 9856, PTX.Opnd.reg 9855] } } :=
  codeSlice_at shardCode_ok (i := 78) rfl

theorem code_7247 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7247]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5152],
          srcs := [PTX.Opnd.reg 9857] } } :=
  codeSlice_at shardCode_ok (i := 79) rfl

theorem code_7248 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7248]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9858],
          srcs := [PTX.Opnd.reg 5156] } } :=
  codeSlice_at shardCode_ok (i := 80) rfl

theorem code_7249 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7249]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9859],
          srcs := [PTX.Opnd.reg 5157] } } :=
  codeSlice_at shardCode_ok (i := 81) rfl

theorem code_7250 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7250]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9860], srcs := [PTX.Opnd.reg 9858, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 82) rfl

theorem code_7251 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7251]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9861], srcs := [PTX.Opnd.reg 9860, PTX.Opnd.reg 9859] } } :=
  codeSlice_at shardCode_ok (i := 83) rfl

theorem code_7252 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7252]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5155],
          srcs := [PTX.Opnd.reg 9861] } } :=
  codeSlice_at shardCode_ok (i := 84) rfl

theorem code_7253 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7253]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5695], srcs := [PTX.Opnd.reg 5598, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 85) rfl

theorem code_7254 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7254]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5696], srcs := [PTX.Opnd.reg 5599, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 86) rfl

theorem code_7255 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7255]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8813],
          srcs := [PTX.Opnd.reg 5695, PTX.Opnd.reg 5696] } } :=
  codeSlice_at shardCode_ok (i := 87) rfl

theorem code_7256 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7256]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8814],
          srcs := [PTX.Opnd.reg 8813, PTX.Opnd.reg 8766] } } :=
  codeSlice_at shardCode_ok (i := 88) rfl

theorem code_7257 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7257]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5159, some 5162], srcs := [PTX.Opnd.reg 8814] } } :=
  codeSlice_at shardCode_ok (i := 89) rfl

theorem code_7258 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7258]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8815],
          srcs := [PTX.Opnd.reg 8814, PTX.Opnd.reg 8766] } } :=
  codeSlice_at shardCode_ok (i := 90) rfl

theorem code_7259 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7259]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8816],
          srcs := [PTX.Opnd.reg 8813, PTX.Opnd.reg 8815] } } :=
  codeSlice_at shardCode_ok (i := 91) rfl

theorem code_7260 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7260]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8817],
          srcs := [PTX.Opnd.reg 8771, PTX.Opnd.reg 8816, PTX.Opnd.reg 8770] } } :=
  codeSlice_at shardCode_ok (i := 92) rfl

theorem code_7261 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7261]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8818],
          srcs := [PTX.Opnd.reg 8817, PTX.Opnd.reg 8816, PTX.Opnd.reg 8773] } } :=
  codeSlice_at shardCode_ok (i := 93) rfl

theorem code_7262 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7262]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8819],
          srcs := [PTX.Opnd.reg 8818, PTX.Opnd.reg 8816, PTX.Opnd.reg 8775] } } :=
  codeSlice_at shardCode_ok (i := 94) rfl

theorem code_7263 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7263]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5160, some 5163], srcs := [PTX.Opnd.reg 8819] } } :=
  codeSlice_at shardCode_ok (i := 95) rfl

theorem code_7264 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7264]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9862],
          srcs := [PTX.Opnd.reg 5159] } } :=
  codeSlice_at shardCode_ok (i := 96) rfl

theorem code_7265 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7265]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9863],
          srcs := [PTX.Opnd.reg 5160] } } :=
  codeSlice_at shardCode_ok (i := 97) rfl

theorem code_7266 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7266]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9864], srcs := [PTX.Opnd.reg 9862, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 98) rfl

theorem code_7267 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7267]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9865], srcs := [PTX.Opnd.reg 9864, PTX.Opnd.reg 9863] } } :=
  codeSlice_at shardCode_ok (i := 99) rfl

theorem code_7268 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7268]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5158],
          srcs := [PTX.Opnd.reg 9865] } } :=
  codeSlice_at shardCode_ok (i := 100) rfl

theorem code_7269 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7269]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9866],
          srcs := [PTX.Opnd.reg 5162] } } :=
  codeSlice_at shardCode_ok (i := 101) rfl

theorem code_7270 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7270]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9867],
          srcs := [PTX.Opnd.reg 5163] } } :=
  codeSlice_at shardCode_ok (i := 102) rfl

theorem code_7271 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7271]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9868], srcs := [PTX.Opnd.reg 9866, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 103) rfl

theorem code_7272 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7272]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9869], srcs := [PTX.Opnd.reg 9868, PTX.Opnd.reg 9867] } } :=
  codeSlice_at shardCode_ok (i := 104) rfl

theorem code_7273 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7273]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5161],
          srcs := [PTX.Opnd.reg 9869] } } :=
  codeSlice_at shardCode_ok (i := 105) rfl

theorem code_7274 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7274]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1561], srcs := [PTX.Opnd.reg 5600] } } :=
  codeSlice_at shardCode_ok (i := 106) rfl

theorem code_7275 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7275]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1562], srcs := [PTX.Opnd.reg 5601] } } :=
  codeSlice_at shardCode_ok (i := 107) rfl

theorem code_7276 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7276]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1563], srcs := [PTX.Opnd.reg 5602] } } :=
  codeSlice_at shardCode_ok (i := 108) rfl

theorem code_7277 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7277]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1564], srcs := [PTX.Opnd.reg 5603] } } :=
  codeSlice_at shardCode_ok (i := 109) rfl

theorem code_7278 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7278]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1565], srcs := [PTX.Opnd.reg 5604] } } :=
  codeSlice_at shardCode_ok (i := 110) rfl

theorem code_7279 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7279]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1566], srcs := [PTX.Opnd.reg 5605] } } :=
  codeSlice_at shardCode_ok (i := 111) rfl

theorem code_7280 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7280]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1567], srcs := [PTX.Opnd.reg 5606] } } :=
  codeSlice_at shardCode_ok (i := 112) rfl

theorem code_7281 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7281]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1568], srcs := [PTX.Opnd.reg 5607] } } :=
  codeSlice_at shardCode_ok (i := 113) rfl

theorem code_7282 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7282]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1569], srcs := [PTX.Opnd.reg 5608] } } :=
  codeSlice_at shardCode_ok (i := 114) rfl

theorem code_7283 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7283]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1570], srcs := [PTX.Opnd.reg 5609] } } :=
  codeSlice_at shardCode_ok (i := 115) rfl

theorem code_7284 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7284]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1571], srcs := [PTX.Opnd.reg 5610] } } :=
  codeSlice_at shardCode_ok (i := 116) rfl

theorem code_7285 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7285]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1572], srcs := [PTX.Opnd.reg 5611] } } :=
  codeSlice_at shardCode_ok (i := 117) rfl

theorem code_7286 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7286]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5697], srcs := [PTX.Opnd.reg 5612, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 118) rfl

theorem code_7287 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7287]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5698], srcs := [PTX.Opnd.reg 5613, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 119) rfl

theorem code_7288 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7288]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8820],
          srcs := [PTX.Opnd.reg 5697, PTX.Opnd.reg 5698] } } :=
  codeSlice_at shardCode_ok (i := 120) rfl

theorem code_7289 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7289]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8821],
          srcs := [PTX.Opnd.reg 8820, PTX.Opnd.reg 8766] } } :=
  codeSlice_at shardCode_ok (i := 121) rfl

theorem code_7290 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7290]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5165, some 5168], srcs := [PTX.Opnd.reg 8821] } } :=
  codeSlice_at shardCode_ok (i := 122) rfl

theorem code_7291 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7291]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8822],
          srcs := [PTX.Opnd.reg 8821, PTX.Opnd.reg 8766] } } :=
  codeSlice_at shardCode_ok (i := 123) rfl

theorem code_7292 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7292]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8823],
          srcs := [PTX.Opnd.reg 8820, PTX.Opnd.reg 8822] } } :=
  codeSlice_at shardCode_ok (i := 124) rfl

theorem code_7293 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7293]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8824],
          srcs := [PTX.Opnd.reg 8771, PTX.Opnd.reg 8823, PTX.Opnd.reg 8770] } } :=
  codeSlice_at shardCode_ok (i := 125) rfl

theorem code_7294 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7294]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8825],
          srcs := [PTX.Opnd.reg 8824, PTX.Opnd.reg 8823, PTX.Opnd.reg 8773] } } :=
  codeSlice_at shardCode_ok (i := 126) rfl

theorem code_7295 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7295]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8826],
          srcs := [PTX.Opnd.reg 8825, PTX.Opnd.reg 8823, PTX.Opnd.reg 8775] } } :=
  codeSlice_at shardCode_ok (i := 127) rfl

theorem code_7296 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7296]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5166, some 5169], srcs := [PTX.Opnd.reg 8826] } } :=
  codeSlice_at shardCode_ok (i := 128) rfl

theorem code_7297 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7297]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9870],
          srcs := [PTX.Opnd.reg 5165] } } :=
  codeSlice_at shardCode_ok (i := 129) rfl

theorem code_7298 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7298]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9871],
          srcs := [PTX.Opnd.reg 5166] } } :=
  codeSlice_at shardCode_ok (i := 130) rfl

theorem code_7299 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7299]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9872], srcs := [PTX.Opnd.reg 9870, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 131) rfl

theorem code_7300 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7300]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9873], srcs := [PTX.Opnd.reg 9872, PTX.Opnd.reg 9871] } } :=
  codeSlice_at shardCode_ok (i := 132) rfl

theorem code_7301 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7301]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5164],
          srcs := [PTX.Opnd.reg 9873] } } :=
  codeSlice_at shardCode_ok (i := 133) rfl

theorem code_7302 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7302]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9874],
          srcs := [PTX.Opnd.reg 5168] } } :=
  codeSlice_at shardCode_ok (i := 134) rfl

theorem code_7303 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7303]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9875],
          srcs := [PTX.Opnd.reg 5169] } } :=
  codeSlice_at shardCode_ok (i := 135) rfl

theorem code_7304 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7304]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9876], srcs := [PTX.Opnd.reg 9874, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 136) rfl

theorem code_7305 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7305]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9877], srcs := [PTX.Opnd.reg 9876, PTX.Opnd.reg 9875] } } :=
  codeSlice_at shardCode_ok (i := 137) rfl

theorem code_7306 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7306]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5167],
          srcs := [PTX.Opnd.reg 9877] } } :=
  codeSlice_at shardCode_ok (i := 138) rfl

theorem code_7307 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7307]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5699], srcs := [PTX.Opnd.reg 5614, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 139) rfl

theorem code_7308 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7308]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5700], srcs := [PTX.Opnd.reg 5615, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 140) rfl

theorem code_7309 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7309]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8827],
          srcs := [PTX.Opnd.reg 5699, PTX.Opnd.reg 5700] } } :=
  codeSlice_at shardCode_ok (i := 141) rfl

theorem code_7310 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7310]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8828],
          srcs := [PTX.Opnd.reg 8827, PTX.Opnd.reg 8766] } } :=
  codeSlice_at shardCode_ok (i := 142) rfl

theorem code_7311 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7311]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5171, some 5174], srcs := [PTX.Opnd.reg 8828] } } :=
  codeSlice_at shardCode_ok (i := 143) rfl

theorem code_7312 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7312]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8829],
          srcs := [PTX.Opnd.reg 8828, PTX.Opnd.reg 8766] } } :=
  codeSlice_at shardCode_ok (i := 144) rfl

theorem code_7313 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7313]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8830],
          srcs := [PTX.Opnd.reg 8827, PTX.Opnd.reg 8829] } } :=
  codeSlice_at shardCode_ok (i := 145) rfl

theorem code_7314 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7314]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8831],
          srcs := [PTX.Opnd.reg 8771, PTX.Opnd.reg 8830, PTX.Opnd.reg 8770] } } :=
  codeSlice_at shardCode_ok (i := 146) rfl

theorem code_7315 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7315]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8832],
          srcs := [PTX.Opnd.reg 8831, PTX.Opnd.reg 8830, PTX.Opnd.reg 8773] } } :=
  codeSlice_at shardCode_ok (i := 147) rfl

theorem code_7316 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7316]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8833],
          srcs := [PTX.Opnd.reg 8832, PTX.Opnd.reg 8830, PTX.Opnd.reg 8775] } } :=
  codeSlice_at shardCode_ok (i := 148) rfl

theorem code_7317 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7317]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5172, some 5175], srcs := [PTX.Opnd.reg 8833] } } :=
  codeSlice_at shardCode_ok (i := 149) rfl

theorem code_7318 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7318]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9878],
          srcs := [PTX.Opnd.reg 5171] } } :=
  codeSlice_at shardCode_ok (i := 150) rfl

theorem code_7319 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7319]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9879],
          srcs := [PTX.Opnd.reg 5172] } } :=
  codeSlice_at shardCode_ok (i := 151) rfl

theorem code_7320 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7320]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9880], srcs := [PTX.Opnd.reg 9878, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 152) rfl

theorem code_7321 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7321]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9881], srcs := [PTX.Opnd.reg 9880, PTX.Opnd.reg 9879] } } :=
  codeSlice_at shardCode_ok (i := 153) rfl

theorem code_7322 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7322]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5170],
          srcs := [PTX.Opnd.reg 9881] } } :=
  codeSlice_at shardCode_ok (i := 154) rfl

theorem code_7323 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7323]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9882],
          srcs := [PTX.Opnd.reg 5174] } } :=
  codeSlice_at shardCode_ok (i := 155) rfl

theorem code_7324 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7324]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9883],
          srcs := [PTX.Opnd.reg 5175] } } :=
  codeSlice_at shardCode_ok (i := 156) rfl

theorem code_7325 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7325]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9884], srcs := [PTX.Opnd.reg 9882, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 157) rfl

theorem code_7326 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7326]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9885], srcs := [PTX.Opnd.reg 9884, PTX.Opnd.reg 9883] } } :=
  codeSlice_at shardCode_ok (i := 158) rfl

theorem code_7327 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7327]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5173],
          srcs := [PTX.Opnd.reg 9885] } } :=
  codeSlice_at shardCode_ok (i := 159) rfl

theorem code_7328 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7328]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5701, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5161, PTX.Opnd.reg 5158] } } :=
  codeSlice_at shardCode_ok (i := 160) rfl

theorem code_7329 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7329]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5702, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5155, PTX.Opnd.reg 5152] } } :=
  codeSlice_at shardCode_ok (i := 161) rfl

theorem code_7330 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7330]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8834],
          srcs := [PTX.Opnd.reg 5702, PTX.Opnd.reg 5701] } } :=
  codeSlice_at shardCode_ok (i := 162) rfl

theorem code_7331 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7331]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5703, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5173, PTX.Opnd.reg 5170] } } :=
  codeSlice_at shardCode_ok (i := 163) rfl

theorem code_7332 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7332]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5704, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5167, PTX.Opnd.reg 5164] } } :=
  codeSlice_at shardCode_ok (i := 164) rfl

theorem code_7333 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7333]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8835],
          srcs := [PTX.Opnd.reg 5704, PTX.Opnd.reg 5703] } } :=
  codeSlice_at shardCode_ok (i := 165) rfl

theorem code_7334 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7334]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5705, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1552, PTX.Opnd.reg 1551] } } :=
  codeSlice_at shardCode_ok (i := 166) rfl

theorem code_7335 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7335]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5706, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1550, PTX.Opnd.reg 1549] } } :=
  codeSlice_at shardCode_ok (i := 167) rfl

theorem code_7336 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7336]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8836],
          srcs := [PTX.Opnd.reg 5706, PTX.Opnd.reg 5705] } } :=
  codeSlice_at shardCode_ok (i := 168) rfl

theorem code_7337 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7337]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5707, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1556, PTX.Opnd.reg 1555] } } :=
  codeSlice_at shardCode_ok (i := 169) rfl

theorem code_7338 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7338]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5708, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1554, PTX.Opnd.reg 1553] } } :=
  codeSlice_at shardCode_ok (i := 170) rfl

theorem code_7339 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7339]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8837],
          srcs := [PTX.Opnd.reg 5708, PTX.Opnd.reg 5707] } } :=
  codeSlice_at shardCode_ok (i := 171) rfl

theorem code_7340 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7340]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5709, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1560, PTX.Opnd.reg 1559] } } :=
  codeSlice_at shardCode_ok (i := 172) rfl

theorem code_7341 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7341]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5710, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1558, PTX.Opnd.reg 1557] } } :=
  codeSlice_at shardCode_ok (i := 173) rfl

theorem code_7342 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7342]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8838],
          srcs := [PTX.Opnd.reg 5710, PTX.Opnd.reg 5709] } } :=
  codeSlice_at shardCode_ok (i := 174) rfl

theorem code_7343 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7343]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5711, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1564, PTX.Opnd.reg 1563] } } :=
  codeSlice_at shardCode_ok (i := 175) rfl

theorem code_7344 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7344]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5712, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1562, PTX.Opnd.reg 1561] } } :=
  codeSlice_at shardCode_ok (i := 176) rfl

theorem code_7345 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7345]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8839],
          srcs := [PTX.Opnd.reg 5712, PTX.Opnd.reg 5711] } } :=
  codeSlice_at shardCode_ok (i := 177) rfl

theorem code_7346 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7346]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5713, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1568, PTX.Opnd.reg 1567] } } :=
  codeSlice_at shardCode_ok (i := 178) rfl

theorem code_7347 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7347]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5714, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1566, PTX.Opnd.reg 1565] } } :=
  codeSlice_at shardCode_ok (i := 179) rfl

theorem code_7348 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7348]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8840],
          srcs := [PTX.Opnd.reg 5714, PTX.Opnd.reg 5713] } } :=
  codeSlice_at shardCode_ok (i := 180) rfl

theorem code_7349 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7349]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5715, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1572, PTX.Opnd.reg 1571] } } :=
  codeSlice_at shardCode_ok (i := 181) rfl

theorem code_7350 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7350]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5716, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1570, PTX.Opnd.reg 1569] } } :=
  codeSlice_at shardCode_ok (i := 182) rfl

theorem code_7351 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7351]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8841],
          srcs := [PTX.Opnd.reg 5716, PTX.Opnd.reg 5715] } } :=
  codeSlice_at shardCode_ok (i := 183) rfl

theorem code_7352 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7352]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1573], srcs := [PTX.Opnd.reg 5616] } } :=
  codeSlice_at shardCode_ok (i := 184) rfl

theorem code_7353 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7353]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1574], srcs := [PTX.Opnd.reg 5617] } } :=
  codeSlice_at shardCode_ok (i := 185) rfl

theorem code_7354 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7354]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1575], srcs := [PTX.Opnd.reg 5618] } } :=
  codeSlice_at shardCode_ok (i := 186) rfl

theorem code_7355 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7355]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1576], srcs := [PTX.Opnd.reg 5619] } } :=
  codeSlice_at shardCode_ok (i := 187) rfl

theorem code_7356 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7356]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1577], srcs := [PTX.Opnd.reg 5620] } } :=
  codeSlice_at shardCode_ok (i := 188) rfl

theorem code_7357 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7357]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1578], srcs := [PTX.Opnd.reg 5621] } } :=
  codeSlice_at shardCode_ok (i := 189) rfl

theorem code_7358 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7358]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1579], srcs := [PTX.Opnd.reg 5622] } } :=
  codeSlice_at shardCode_ok (i := 190) rfl

theorem code_7359 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7359]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1580], srcs := [PTX.Opnd.reg 5623] } } :=
  codeSlice_at shardCode_ok (i := 191) rfl

theorem code_7360 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7360]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1581], srcs := [PTX.Opnd.reg 5624] } } :=
  codeSlice_at shardCode_ok (i := 192) rfl

theorem code_7361 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7361]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1582], srcs := [PTX.Opnd.reg 5625] } } :=
  codeSlice_at shardCode_ok (i := 193) rfl

theorem code_7362 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7362]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1583], srcs := [PTX.Opnd.reg 5626] } } :=
  codeSlice_at shardCode_ok (i := 194) rfl

theorem code_7363 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7363]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1584], srcs := [PTX.Opnd.reg 5627] } } :=
  codeSlice_at shardCode_ok (i := 195) rfl

theorem code_7364 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7364]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1585], srcs := [PTX.Opnd.reg 5628] } } :=
  codeSlice_at shardCode_ok (i := 196) rfl

theorem code_7365 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7365]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1586], srcs := [PTX.Opnd.reg 5629] } } :=
  codeSlice_at shardCode_ok (i := 197) rfl

theorem code_7366 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7366]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1587], srcs := [PTX.Opnd.reg 5630] } } :=
  codeSlice_at shardCode_ok (i := 198) rfl

theorem code_7367 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7367]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1588], srcs := [PTX.Opnd.reg 5631] } } :=
  codeSlice_at shardCode_ok (i := 199) rfl

theorem code_7368 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7368]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1589], srcs := [PTX.Opnd.reg 5632] } } :=
  codeSlice_at shardCode_ok (i := 200) rfl

theorem code_7369 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7369]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1590], srcs := [PTX.Opnd.reg 5633] } } :=
  codeSlice_at shardCode_ok (i := 201) rfl

theorem code_7370 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7370]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1591], srcs := [PTX.Opnd.reg 5634] } } :=
  codeSlice_at shardCode_ok (i := 202) rfl

theorem code_7371 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7371]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1592], srcs := [PTX.Opnd.reg 5635] } } :=
  codeSlice_at shardCode_ok (i := 203) rfl

theorem code_7372 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7372]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1593], srcs := [PTX.Opnd.reg 5636] } } :=
  codeSlice_at shardCode_ok (i := 204) rfl

theorem code_7373 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7373]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1594], srcs := [PTX.Opnd.reg 5637] } } :=
  codeSlice_at shardCode_ok (i := 205) rfl

theorem code_7374 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7374]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1595], srcs := [PTX.Opnd.reg 5638] } } :=
  codeSlice_at shardCode_ok (i := 206) rfl

theorem code_7375 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7375]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1596], srcs := [PTX.Opnd.reg 5639] } } :=
  codeSlice_at shardCode_ok (i := 207) rfl

theorem code_7376 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7376]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1597], srcs := [PTX.Opnd.reg 5640] } } :=
  codeSlice_at shardCode_ok (i := 208) rfl

theorem code_7377 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7377]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1598], srcs := [PTX.Opnd.reg 5641] } } :=
  codeSlice_at shardCode_ok (i := 209) rfl

theorem code_7378 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7378]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1599], srcs := [PTX.Opnd.reg 5642] } } :=
  codeSlice_at shardCode_ok (i := 210) rfl

theorem code_7379 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7379]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1600], srcs := [PTX.Opnd.reg 5643] } } :=
  codeSlice_at shardCode_ok (i := 211) rfl

theorem code_7380 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7380]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1601], srcs := [PTX.Opnd.reg 5644] } } :=
  codeSlice_at shardCode_ok (i := 212) rfl

theorem code_7381 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7381]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1602], srcs := [PTX.Opnd.reg 5645] } } :=
  codeSlice_at shardCode_ok (i := 213) rfl

theorem code_7382 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7382]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1603], srcs := [PTX.Opnd.reg 5646] } } :=
  codeSlice_at shardCode_ok (i := 214) rfl

theorem code_7383 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7383]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1604], srcs := [PTX.Opnd.reg 5647] } } :=
  codeSlice_at shardCode_ok (i := 215) rfl

theorem code_7384 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7384]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5717, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1576, PTX.Opnd.reg 1575] } } :=
  codeSlice_at shardCode_ok (i := 216) rfl

theorem code_7385 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7385]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5718, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1574, PTX.Opnd.reg 1573] } } :=
  codeSlice_at shardCode_ok (i := 217) rfl

theorem code_7386 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7386]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8842],
          srcs := [PTX.Opnd.reg 5718, PTX.Opnd.reg 5717] } } :=
  codeSlice_at shardCode_ok (i := 218) rfl

theorem code_7387 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7387]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5719, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1580, PTX.Opnd.reg 1579] } } :=
  codeSlice_at shardCode_ok (i := 219) rfl

theorem code_7388 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7388]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5720, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1578, PTX.Opnd.reg 1577] } } :=
  codeSlice_at shardCode_ok (i := 220) rfl

theorem code_7389 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7389]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8843],
          srcs := [PTX.Opnd.reg 5720, PTX.Opnd.reg 5719] } } :=
  codeSlice_at shardCode_ok (i := 221) rfl

theorem code_7390 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7390]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5721, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1584, PTX.Opnd.reg 1583] } } :=
  codeSlice_at shardCode_ok (i := 222) rfl

theorem code_7391 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7391]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5722, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1582, PTX.Opnd.reg 1581] } } :=
  codeSlice_at shardCode_ok (i := 223) rfl

theorem code_7392 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7392]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8844],
          srcs := [PTX.Opnd.reg 5722, PTX.Opnd.reg 5721] } } :=
  codeSlice_at shardCode_ok (i := 224) rfl

theorem code_7393 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7393]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5723, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1588, PTX.Opnd.reg 1587] } } :=
  codeSlice_at shardCode_ok (i := 225) rfl

theorem code_7394 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7394]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5724, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1586, PTX.Opnd.reg 1585] } } :=
  codeSlice_at shardCode_ok (i := 226) rfl

theorem code_7395 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7395]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8845],
          srcs := [PTX.Opnd.reg 5724, PTX.Opnd.reg 5723] } } :=
  codeSlice_at shardCode_ok (i := 227) rfl

theorem code_7396 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7396]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5725, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1592, PTX.Opnd.reg 1591] } } :=
  codeSlice_at shardCode_ok (i := 228) rfl

theorem code_7397 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7397]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5726, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1590, PTX.Opnd.reg 1589] } } :=
  codeSlice_at shardCode_ok (i := 229) rfl

theorem code_7398 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7398]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8846],
          srcs := [PTX.Opnd.reg 5726, PTX.Opnd.reg 5725] } } :=
  codeSlice_at shardCode_ok (i := 230) rfl

theorem code_7399 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7399]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5727, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1596, PTX.Opnd.reg 1595] } } :=
  codeSlice_at shardCode_ok (i := 231) rfl

theorem code_7400 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7400]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5728, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1594, PTX.Opnd.reg 1593] } } :=
  codeSlice_at shardCode_ok (i := 232) rfl

theorem code_7401 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7401]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8847],
          srcs := [PTX.Opnd.reg 5728, PTX.Opnd.reg 5727] } } :=
  codeSlice_at shardCode_ok (i := 233) rfl

theorem code_7402 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7402]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5729, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1600, PTX.Opnd.reg 1599] } } :=
  codeSlice_at shardCode_ok (i := 234) rfl

theorem code_7403 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7403]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5730, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1598, PTX.Opnd.reg 1597] } } :=
  codeSlice_at shardCode_ok (i := 235) rfl

theorem code_7404 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7404]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8848],
          srcs := [PTX.Opnd.reg 5730, PTX.Opnd.reg 5729] } } :=
  codeSlice_at shardCode_ok (i := 236) rfl

theorem code_7405 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7405]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5731, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1604, PTX.Opnd.reg 1603] } } :=
  codeSlice_at shardCode_ok (i := 237) rfl

theorem code_7406 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7406]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5732, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1602, PTX.Opnd.reg 1601] } } :=
  codeSlice_at shardCode_ok (i := 238) rfl

theorem code_7407 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7407]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8849],
          srcs := [PTX.Opnd.reg 5732, PTX.Opnd.reg 5731] } } :=
  codeSlice_at shardCode_ok (i := 239) rfl

theorem code_7408 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7408]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5733, some 5734], srcs := [PTX.Opnd.reg 8764] } } :=
  codeSlice_at shardCode_ok (i := 240) rfl

theorem code_7409 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7409]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5735, some 5736], srcs := [PTX.Opnd.reg 8763] } } :=
  codeSlice_at shardCode_ok (i := 241) rfl

theorem code_7410 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7410]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5737, some 5738], srcs := [PTX.Opnd.reg 8762] } } :=
  codeSlice_at shardCode_ok (i := 242) rfl

theorem code_7411 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7411]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5739, some 5740], srcs := [PTX.Opnd.reg 8761] } } :=
  codeSlice_at shardCode_ok (i := 243) rfl

theorem code_7412 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7412]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5741, some 5742], srcs := [PTX.Opnd.reg 8760] } } :=
  codeSlice_at shardCode_ok (i := 244) rfl

theorem code_7413 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7413]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5743, some 5744], srcs := [PTX.Opnd.reg 8759] } } :=
  codeSlice_at shardCode_ok (i := 245) rfl

theorem code_7414 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7414]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5745, some 5746], srcs := [PTX.Opnd.reg 8758] } } :=
  codeSlice_at shardCode_ok (i := 246) rfl

theorem code_7415 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7415]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5747, some 5748], srcs := [PTX.Opnd.reg 8757] } } :=
  codeSlice_at shardCode_ok (i := 247) rfl

theorem code_7416 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7416]? = some
    { guard := none,
      op := PTX.Op.tcSt 5183 [PTX.Opnd.reg 5747, PTX.Opnd.reg 5748, PTX.Opnd.reg 5745, PTX.Opnd.reg
          5746, PTX.Opnd.reg 5743, PTX.Opnd.reg 5744, PTX.Opnd.reg 5741, PTX.Opnd.reg 5742,
          PTX.Opnd.reg 5739, PTX.Opnd.reg 5740, PTX.Opnd.reg 5737, PTX.Opnd.reg 5738, PTX.Opnd.reg
          5735, PTX.Opnd.reg 5736, PTX.Opnd.reg 5733, PTX.Opnd.reg 5734]
        (PTX.TcShape.s32x32b) } :=
  codeSlice_at shardCode_ok (i := 248) rfl

theorem code_7417 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7417]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5749, some 5750], srcs := [PTX.Opnd.reg 8799] } } :=
  codeSlice_at shardCode_ok (i := 249) rfl

theorem code_7418 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7418]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5751, some 5752], srcs := [PTX.Opnd.reg 8798] } } :=
  codeSlice_at shardCode_ok (i := 250) rfl

theorem code_7419 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7419]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5753, some 5754], srcs := [PTX.Opnd.reg 8805] } } :=
  codeSlice_at shardCode_ok (i := 251) rfl

theorem code_7420 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7420]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5755, some 5756], srcs := [PTX.Opnd.reg 8804] } } :=
  codeSlice_at shardCode_ok (i := 252) rfl

theorem code_7421 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7421]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5757, some 5758], srcs := [PTX.Opnd.reg 8803] } } :=
  codeSlice_at shardCode_ok (i := 253) rfl

theorem code_7422 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7422]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5759, some 5760], srcs := [PTX.Opnd.reg 8802] } } :=
  codeSlice_at shardCode_ok (i := 254) rfl

theorem code_7423 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7423]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5761, some 5762], srcs := [PTX.Opnd.reg 8801] } } :=
  codeSlice_at shardCode_ok (i := 255) rfl

theorem code_7424 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7424]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5763, some 5764], srcs := [PTX.Opnd.reg 8800] } } :=
  codeSlice_at shardCode_ok (i := 256) rfl

theorem code_7425 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7425]? = some
    { guard := none,
      op := PTX.Op.tcSt 5185 [PTX.Opnd.reg 5763, PTX.Opnd.reg 5764, PTX.Opnd.reg 5761, PTX.Opnd.reg
          5762, PTX.Opnd.reg 5759, PTX.Opnd.reg 5760, PTX.Opnd.reg 5751, PTX.Opnd.reg 5752,
          PTX.Opnd.reg 5757, PTX.Opnd.reg 5758, PTX.Opnd.reg 5755, PTX.Opnd.reg 5756, PTX.Opnd.reg
          5753, PTX.Opnd.reg 5754, PTX.Opnd.reg 5749, PTX.Opnd.reg 5750]
        (PTX.TcShape.s32x32b) } :=
  codeSlice_at shardCode_ok (i := 257) rfl

theorem code_7426 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7426]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5765, some 5766], srcs := [PTX.Opnd.reg 8835] } } :=
  codeSlice_at shardCode_ok (i := 258) rfl

theorem code_7427 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7427]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5767, some 5768], srcs := [PTX.Opnd.reg 8834] } } :=
  codeSlice_at shardCode_ok (i := 259) rfl

theorem code_7428 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7428]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5769, some 5770], srcs := [PTX.Opnd.reg 8841] } } :=
  codeSlice_at shardCode_ok (i := 260) rfl

theorem code_7429 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7429]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5771, some 5772], srcs := [PTX.Opnd.reg 8840] } } :=
  codeSlice_at shardCode_ok (i := 261) rfl

theorem code_7430 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7430]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5773, some 5774], srcs := [PTX.Opnd.reg 8839] } } :=
  codeSlice_at shardCode_ok (i := 262) rfl

theorem code_7431 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7431]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5775, some 5776], srcs := [PTX.Opnd.reg 8838] } } :=
  codeSlice_at shardCode_ok (i := 263) rfl

theorem code_7432 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7432]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5777, some 5778], srcs := [PTX.Opnd.reg 8837] } } :=
  codeSlice_at shardCode_ok (i := 264) rfl

theorem code_7433 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7433]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5779, some 5780], srcs := [PTX.Opnd.reg 8836] } } :=
  codeSlice_at shardCode_ok (i := 265) rfl

theorem code_7434 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7434]? = some
    { guard := none,
      op := PTX.Op.tcSt 5181 [PTX.Opnd.reg 5779, PTX.Opnd.reg 5780, PTX.Opnd.reg 5777, PTX.Opnd.reg
          5778, PTX.Opnd.reg 5775, PTX.Opnd.reg 5776, PTX.Opnd.reg 5767, PTX.Opnd.reg 5768,
          PTX.Opnd.reg 5773, PTX.Opnd.reg 5774, PTX.Opnd.reg 5771, PTX.Opnd.reg 5772, PTX.Opnd.reg
          5769, PTX.Opnd.reg 5770, PTX.Opnd.reg 5765, PTX.Opnd.reg 5766]
        (PTX.TcShape.s32x32b) } :=
  codeSlice_at shardCode_ok (i := 266) rfl

theorem code_7435 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7435]? = some
    { guard := none, op := PTX.Op.tcWaitSt } :=
  codeSlice_at shardCode_ok (i := 267) rfl

theorem code_7436 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7436]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5781],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 268) rfl

theorem code_7437 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7437]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 5187 96 (PTX.Opnd.imm 0) (PTX.Opnd.reg 5781) false true
        (PTX.MbarScope.cta) (some 8850) } :=
  codeSlice_at shardCode_ok (i := 269) rfl

theorem code_7438 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7438]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5782, some 5783], srcs := [PTX.Opnd.reg 8849] } } :=
  codeSlice_at shardCode_ok (i := 270) rfl

theorem code_7439 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7439]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5784, some 5785], srcs := [PTX.Opnd.reg 8848] } } :=
  codeSlice_at shardCode_ok (i := 271) rfl

theorem code_7440 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7440]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5786, some 5787], srcs := [PTX.Opnd.reg 8847] } } :=
  codeSlice_at shardCode_ok (i := 272) rfl

theorem code_7441 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7441]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5788, some 5789], srcs := [PTX.Opnd.reg 8846] } } :=
  codeSlice_at shardCode_ok (i := 273) rfl

theorem code_7442 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7442]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5790, some 5791], srcs := [PTX.Opnd.reg 8845] } } :=
  codeSlice_at shardCode_ok (i := 274) rfl

theorem code_7443 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7443]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5792, some 5793], srcs := [PTX.Opnd.reg 8844] } } :=
  codeSlice_at shardCode_ok (i := 275) rfl

theorem code_7444 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7444]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5794, some 5795], srcs := [PTX.Opnd.reg 8843] } } :=
  codeSlice_at shardCode_ok (i := 276) rfl

theorem code_7445 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7445]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5796, some 5797], srcs := [PTX.Opnd.reg 8842] } } :=
  codeSlice_at shardCode_ok (i := 277) rfl

theorem code_7446 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7446]? = some
    { guard := none,
      op := PTX.Op.tcSt 5184 [PTX.Opnd.reg 5796, PTX.Opnd.reg 5797, PTX.Opnd.reg 5794, PTX.Opnd.reg
          5795, PTX.Opnd.reg 5792, PTX.Opnd.reg 5793, PTX.Opnd.reg 5790, PTX.Opnd.reg 5791,
          PTX.Opnd.reg 5788, PTX.Opnd.reg 5789, PTX.Opnd.reg 5786, PTX.Opnd.reg 5787, PTX.Opnd.reg
          5784, PTX.Opnd.reg 5785, PTX.Opnd.reg 5782, PTX.Opnd.reg 5783]
        (PTX.TcShape.s32x32b) } :=
  codeSlice_at shardCode_ok (i := 278) rfl

theorem code_7447 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7447]? = some
    { guard := none, op := PTX.Op.tcWaitSt } :=
  codeSlice_at shardCode_ok (i := 279) rfl

theorem code_7448 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7448]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.barWarp, ty := none, dsts := [], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 280) rfl

theorem code_7449 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7449]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 5798, some 647], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 281) rfl

theorem code_7450 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7450]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 648],
          srcs := [PTX.Opnd.reg 647] } } :=
  codeSlice_at shardCode_ok (i := 282) rfl

theorem code_7451 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7451]? = some
    { guard := some (648, false), op := PTX.Op.bra 7458 false } :=
  codeSlice_at shardCode_ok (i := 283) rfl

theorem code_7452 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7452]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 649], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 284) rfl

theorem code_7453 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7453]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 1056],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 649] } } :=
  codeSlice_at shardCode_ok (i := 285) rfl

theorem code_7454 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7454]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 16,
          sat := false, dsts := [some 5799], srcs := [PTX.Opnd.reg 1056, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 286) rfl

theorem code_7455 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7455]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5800], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 5799] } } :=
  codeSlice_at shardCode_ok (i := 287) rfl

theorem code_7456 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7456]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5801],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 288) rfl

theorem code_7457 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7457]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 5800 112 (PTX.Opnd.imm 0) (PTX.Opnd.reg 5801) false true
        (PTX.MbarScope.cta) (some 8851) } :=
  codeSlice_at shardCode_ok (i := 289) rfl

theorem code_7458 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7458]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 650], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 290) rfl

theorem code_7459 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7459]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 1057],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 650] } } :=
  codeSlice_at shardCode_ok (i := 291) rfl

theorem code_7460 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7460]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 16,
          sat := false, dsts := [some 5803], srcs := [PTX.Opnd.reg 1057, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 292) rfl

theorem code_7461 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7461]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5804], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 5803] } } :=
  codeSlice_at shardCode_ok (i := 293) rfl

theorem code_7462 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7462]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5802], srcs := [PTX.Opnd.reg 5804, PTX.Opnd.imm 192] } } :=
  codeSlice_at shardCode_ok (i := 294) rfl

theorem code_7463 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7463]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9886 5802 0 (PTX.Opnd.reg 7258) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 295) rfl

theorem code_7464 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7464]? = some
    { guard := some (9886, false), op := PTX.Op.bra 7466 true } :=
  codeSlice_at shardCode_ok (i := 296) rfl

theorem code_7465 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7465]? = some
    { guard := none, op := PTX.Op.bra 7463 true } :=
  codeSlice_at shardCode_ok (i := 297) rfl

theorem code_7466 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7466]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5805], srcs := [PTX.Opnd.reg 7257, PTX.Opnd.reg 1492] } } :=
  codeSlice_at shardCode_ok (i := 298) rfl

theorem code_7467 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7467]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5806],
          srcs := [PTX.Opnd.f32imm 0] } } :=
  codeSlice_at shardCode_ok (i := 299) rfl

theorem code_7468 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7468]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8852],
          srcs := [PTX.Opnd.reg 5805, PTX.Opnd.reg 5806] } } :=
  codeSlice_at shardCode_ok (i := 300) rfl

theorem code_7469 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7469]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8853],
          srcs := [PTX.Opnd.reg 1493, PTX.Opnd.reg 1494] } } :=
  codeSlice_at shardCode_ok (i := 301) rfl

theorem code_7470 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7470]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8854],
          srcs := [PTX.Opnd.reg 8852, PTX.Opnd.reg 8853] } } :=
  codeSlice_at shardCode_ok (i := 302) rfl

theorem code_7471 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7471]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8855],
          srcs := [PTX.Opnd.reg 1495, PTX.Opnd.reg 1496] } } :=
  codeSlice_at shardCode_ok (i := 303) rfl

theorem code_7472 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7472]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8856],
          srcs := [PTX.Opnd.reg 1497, PTX.Opnd.reg 1498] } } :=
  codeSlice_at shardCode_ok (i := 304) rfl

theorem code_7473 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7473]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8857],
          srcs := [PTX.Opnd.reg 1499, PTX.Opnd.reg 1500] } } :=
  codeSlice_at shardCode_ok (i := 305) rfl

theorem code_7474 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7474]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8858],
          srcs := [PTX.Opnd.reg 1501, PTX.Opnd.reg 1502] } } :=
  codeSlice_at shardCode_ok (i := 306) rfl

theorem code_7475 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7475]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8859],
          srcs := [PTX.Opnd.reg 8854, PTX.Opnd.reg 8858] } } :=
  codeSlice_at shardCode_ok (i := 307) rfl

theorem code_7476 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7476]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8860],
          srcs := [PTX.Opnd.reg 1503, PTX.Opnd.reg 1504] } } :=
  codeSlice_at shardCode_ok (i := 308) rfl

theorem code_7477 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7477]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8861],
          srcs := [PTX.Opnd.reg 8855, PTX.Opnd.reg 8860] } } :=
  codeSlice_at shardCode_ok (i := 309) rfl

theorem code_7478 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7478]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8862],
          srcs := [PTX.Opnd.reg 1505, PTX.Opnd.reg 1506] } } :=
  codeSlice_at shardCode_ok (i := 310) rfl

theorem code_7479 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7479]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8863],
          srcs := [PTX.Opnd.reg 8856, PTX.Opnd.reg 8862] } } :=
  codeSlice_at shardCode_ok (i := 311) rfl

theorem code_7480 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7480]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8864],
          srcs := [PTX.Opnd.reg 1507, PTX.Opnd.reg 1508] } } :=
  codeSlice_at shardCode_ok (i := 312) rfl

theorem code_7481 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7481]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8865],
          srcs := [PTX.Opnd.reg 8857, PTX.Opnd.reg 8864] } } :=
  codeSlice_at shardCode_ok (i := 313) rfl

theorem code_7482 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7482]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8866],
          srcs := [PTX.Opnd.reg 1509, PTX.Opnd.reg 1510] } } :=
  codeSlice_at shardCode_ok (i := 314) rfl

theorem code_7483 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7483]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8867],
          srcs := [PTX.Opnd.reg 8859, PTX.Opnd.reg 8866] } } :=
  codeSlice_at shardCode_ok (i := 315) rfl

theorem code_7484 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7484]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8868],
          srcs := [PTX.Opnd.reg 1511, PTX.Opnd.reg 1512] } } :=
  codeSlice_at shardCode_ok (i := 316) rfl

theorem code_7485 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7485]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8869],
          srcs := [PTX.Opnd.reg 8861, PTX.Opnd.reg 8868] } } :=
  codeSlice_at shardCode_ok (i := 317) rfl

theorem code_7486 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7486]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8870],
          srcs := [PTX.Opnd.reg 1513, PTX.Opnd.reg 1514] } } :=
  codeSlice_at shardCode_ok (i := 318) rfl

theorem code_7487 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7487]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8871],
          srcs := [PTX.Opnd.reg 8863, PTX.Opnd.reg 8870] } } :=
  codeSlice_at shardCode_ok (i := 319) rfl

theorem code_7488 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7488]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8872],
          srcs := [PTX.Opnd.reg 1515, PTX.Opnd.reg 1516] } } :=
  codeSlice_at shardCode_ok (i := 320) rfl

theorem code_7489 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7489]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8873],
          srcs := [PTX.Opnd.reg 8865, PTX.Opnd.reg 8872] } } :=
  codeSlice_at shardCode_ok (i := 321) rfl

theorem code_7490 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7490]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8874],
          srcs := [PTX.Opnd.reg 1517, PTX.Opnd.reg 1518] } } :=
  codeSlice_at shardCode_ok (i := 322) rfl

theorem code_7491 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7491]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8875],
          srcs := [PTX.Opnd.reg 8867, PTX.Opnd.reg 8874] } } :=
  codeSlice_at shardCode_ok (i := 323) rfl

theorem code_7492 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7492]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8876],
          srcs := [PTX.Opnd.reg 1519, PTX.Opnd.reg 1520] } } :=
  codeSlice_at shardCode_ok (i := 324) rfl

theorem code_7493 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7493]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8877],
          srcs := [PTX.Opnd.reg 8869, PTX.Opnd.reg 8876] } } :=
  codeSlice_at shardCode_ok (i := 325) rfl

theorem code_7494 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7494]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8878],
          srcs := [PTX.Opnd.reg 1521, PTX.Opnd.reg 1522] } } :=
  codeSlice_at shardCode_ok (i := 326) rfl

theorem code_7495 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7495]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8879],
          srcs := [PTX.Opnd.reg 8871, PTX.Opnd.reg 8878] } } :=
  codeSlice_at shardCode_ok (i := 327) rfl

theorem code_7496 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7496]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8880],
          srcs := [PTX.Opnd.reg 1523, PTX.Opnd.reg 1524] } } :=
  codeSlice_at shardCode_ok (i := 328) rfl

theorem code_7497 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7497]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8881],
          srcs := [PTX.Opnd.reg 8873, PTX.Opnd.reg 8880] } } :=
  codeSlice_at shardCode_ok (i := 329) rfl

theorem code_7498 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7498]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8882],
          srcs := [PTX.Opnd.reg 1525, PTX.Opnd.reg 1526] } } :=
  codeSlice_at shardCode_ok (i := 330) rfl

theorem code_7499 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7499]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8883],
          srcs := [PTX.Opnd.reg 8875, PTX.Opnd.reg 8882] } } :=
  codeSlice_at shardCode_ok (i := 331) rfl

theorem code_7500 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7500]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8884],
          srcs := [PTX.Opnd.reg 1527, PTX.Opnd.reg 1528] } } :=
  codeSlice_at shardCode_ok (i := 332) rfl

theorem code_7501 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7501]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8885],
          srcs := [PTX.Opnd.reg 8877, PTX.Opnd.reg 8884] } } :=
  codeSlice_at shardCode_ok (i := 333) rfl

theorem code_7502 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7502]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8886],
          srcs := [PTX.Opnd.reg 1529, PTX.Opnd.reg 1530] } } :=
  codeSlice_at shardCode_ok (i := 334) rfl

theorem code_7503 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7503]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8887],
          srcs := [PTX.Opnd.reg 8879, PTX.Opnd.reg 8886] } } :=
  codeSlice_at shardCode_ok (i := 335) rfl

theorem code_7504 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7504]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8888],
          srcs := [PTX.Opnd.reg 1531, PTX.Opnd.reg 1532] } } :=
  codeSlice_at shardCode_ok (i := 336) rfl

theorem code_7505 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7505]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8889],
          srcs := [PTX.Opnd.reg 8881, PTX.Opnd.reg 8888] } } :=
  codeSlice_at shardCode_ok (i := 337) rfl

theorem code_7506 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7506]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8890],
          srcs := [PTX.Opnd.reg 1533, PTX.Opnd.reg 1534] } } :=
  codeSlice_at shardCode_ok (i := 338) rfl

theorem code_7507 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7507]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8891],
          srcs := [PTX.Opnd.reg 8883, PTX.Opnd.reg 8890] } } :=
  codeSlice_at shardCode_ok (i := 339) rfl

theorem code_7508 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7508]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8892],
          srcs := [PTX.Opnd.reg 1535, PTX.Opnd.reg 1536] } } :=
  codeSlice_at shardCode_ok (i := 340) rfl

theorem code_7509 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7509]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8893],
          srcs := [PTX.Opnd.reg 8885, PTX.Opnd.reg 8892] } } :=
  codeSlice_at shardCode_ok (i := 341) rfl

theorem code_7510 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7510]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8894],
          srcs := [PTX.Opnd.reg 5128, PTX.Opnd.reg 5131] } } :=
  codeSlice_at shardCode_ok (i := 342) rfl

theorem code_7511 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7511]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8895],
          srcs := [PTX.Opnd.reg 8887, PTX.Opnd.reg 8894] } } :=
  codeSlice_at shardCode_ok (i := 343) rfl

theorem code_7512 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7512]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8896],
          srcs := [PTX.Opnd.reg 5134, PTX.Opnd.reg 5137] } } :=
  codeSlice_at shardCode_ok (i := 344) rfl

theorem code_7513 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7513]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8897],
          srcs := [PTX.Opnd.reg 8889, PTX.Opnd.reg 8896] } } :=
  codeSlice_at shardCode_ok (i := 345) rfl

theorem code_7514 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7514]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8898],
          srcs := [PTX.Opnd.reg 1537, PTX.Opnd.reg 1538] } } :=
  codeSlice_at shardCode_ok (i := 346) rfl

theorem code_7515 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7515]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8899],
          srcs := [PTX.Opnd.reg 8891, PTX.Opnd.reg 8898] } } :=
  codeSlice_at shardCode_ok (i := 347) rfl

theorem code_7516 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7516]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8900],
          srcs := [PTX.Opnd.reg 1539, PTX.Opnd.reg 1540] } } :=
  codeSlice_at shardCode_ok (i := 348) rfl

theorem code_7517 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7517]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8901],
          srcs := [PTX.Opnd.reg 8893, PTX.Opnd.reg 8900] } } :=
  codeSlice_at shardCode_ok (i := 349) rfl

theorem code_7518 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7518]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8902],
          srcs := [PTX.Opnd.reg 1541, PTX.Opnd.reg 1542] } } :=
  codeSlice_at shardCode_ok (i := 350) rfl

theorem code_7519 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7519]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8903],
          srcs := [PTX.Opnd.reg 8895, PTX.Opnd.reg 8902] } } :=
  codeSlice_at shardCode_ok (i := 351) rfl

theorem code_7520 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7520]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8904],
          srcs := [PTX.Opnd.reg 1543, PTX.Opnd.reg 1544] } } :=
  codeSlice_at shardCode_ok (i := 352) rfl

theorem code_7521 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7521]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8905],
          srcs := [PTX.Opnd.reg 8897, PTX.Opnd.reg 8904] } } :=
  codeSlice_at shardCode_ok (i := 353) rfl

theorem code_7522 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7522]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8906],
          srcs := [PTX.Opnd.reg 1545, PTX.Opnd.reg 1546] } } :=
  codeSlice_at shardCode_ok (i := 354) rfl

theorem code_7523 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7523]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8907],
          srcs := [PTX.Opnd.reg 8899, PTX.Opnd.reg 8906] } } :=
  codeSlice_at shardCode_ok (i := 355) rfl

theorem code_7524 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7524]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8908],
          srcs := [PTX.Opnd.reg 1547, PTX.Opnd.reg 1548] } } :=
  codeSlice_at shardCode_ok (i := 356) rfl

theorem code_7525 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7525]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8909],
          srcs := [PTX.Opnd.reg 8901, PTX.Opnd.reg 8908] } } :=
  codeSlice_at shardCode_ok (i := 357) rfl

theorem code_7526 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7526]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8910],
          srcs := [PTX.Opnd.reg 5140, PTX.Opnd.reg 5143] } } :=
  codeSlice_at shardCode_ok (i := 358) rfl

theorem code_7527 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7527]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8911],
          srcs := [PTX.Opnd.reg 8903, PTX.Opnd.reg 8910] } } :=
  codeSlice_at shardCode_ok (i := 359) rfl

theorem code_7528 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7528]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8912],
          srcs := [PTX.Opnd.reg 5146, PTX.Opnd.reg 5149] } } :=
  codeSlice_at shardCode_ok (i := 360) rfl

theorem code_7529 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7529]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8913],
          srcs := [PTX.Opnd.reg 8905, PTX.Opnd.reg 8912] } } :=
  codeSlice_at shardCode_ok (i := 361) rfl

theorem code_7530 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7530]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8914],
          srcs := [PTX.Opnd.reg 1549, PTX.Opnd.reg 1550] } } :=
  codeSlice_at shardCode_ok (i := 362) rfl

theorem code_7531 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7531]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8915],
          srcs := [PTX.Opnd.reg 8907, PTX.Opnd.reg 8914] } } :=
  codeSlice_at shardCode_ok (i := 363) rfl

theorem code_7532 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7532]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8916],
          srcs := [PTX.Opnd.reg 1551, PTX.Opnd.reg 1552] } } :=
  codeSlice_at shardCode_ok (i := 364) rfl

theorem code_7533 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7533]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8917],
          srcs := [PTX.Opnd.reg 8909, PTX.Opnd.reg 8916] } } :=
  codeSlice_at shardCode_ok (i := 365) rfl

theorem code_7534 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7534]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8918],
          srcs := [PTX.Opnd.reg 1553, PTX.Opnd.reg 1554] } } :=
  codeSlice_at shardCode_ok (i := 366) rfl

theorem code_7535 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7535]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8919],
          srcs := [PTX.Opnd.reg 8911, PTX.Opnd.reg 8918] } } :=
  codeSlice_at shardCode_ok (i := 367) rfl

theorem code_7536 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7536]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8920],
          srcs := [PTX.Opnd.reg 1555, PTX.Opnd.reg 1556] } } :=
  codeSlice_at shardCode_ok (i := 368) rfl

theorem code_7537 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7537]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8921],
          srcs := [PTX.Opnd.reg 8913, PTX.Opnd.reg 8920] } } :=
  codeSlice_at shardCode_ok (i := 369) rfl

theorem code_7538 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7538]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8922],
          srcs := [PTX.Opnd.reg 1557, PTX.Opnd.reg 1558] } } :=
  codeSlice_at shardCode_ok (i := 370) rfl

theorem code_7539 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7539]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8923],
          srcs := [PTX.Opnd.reg 8915, PTX.Opnd.reg 8922] } } :=
  codeSlice_at shardCode_ok (i := 371) rfl

theorem code_7540 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7540]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8924],
          srcs := [PTX.Opnd.reg 1559, PTX.Opnd.reg 1560] } } :=
  codeSlice_at shardCode_ok (i := 372) rfl

theorem code_7541 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7541]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8925],
          srcs := [PTX.Opnd.reg 8917, PTX.Opnd.reg 8924] } } :=
  codeSlice_at shardCode_ok (i := 373) rfl

theorem code_7542 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7542]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8926],
          srcs := [PTX.Opnd.reg 5152, PTX.Opnd.reg 5155] } } :=
  codeSlice_at shardCode_ok (i := 374) rfl

theorem code_7543 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7543]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8927],
          srcs := [PTX.Opnd.reg 8919, PTX.Opnd.reg 8926] } } :=
  codeSlice_at shardCode_ok (i := 375) rfl

theorem code_7544 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7544]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8928],
          srcs := [PTX.Opnd.reg 5158, PTX.Opnd.reg 5161] } } :=
  codeSlice_at shardCode_ok (i := 376) rfl

theorem code_7545 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7545]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8929],
          srcs := [PTX.Opnd.reg 8921, PTX.Opnd.reg 8928] } } :=
  codeSlice_at shardCode_ok (i := 377) rfl

theorem code_7546 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7546]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8930],
          srcs := [PTX.Opnd.reg 1561, PTX.Opnd.reg 1562] } } :=
  codeSlice_at shardCode_ok (i := 378) rfl

theorem code_7547 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7547]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8931],
          srcs := [PTX.Opnd.reg 8923, PTX.Opnd.reg 8930] } } :=
  codeSlice_at shardCode_ok (i := 379) rfl

theorem code_7548 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7548]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8932],
          srcs := [PTX.Opnd.reg 1563, PTX.Opnd.reg 1564] } } :=
  codeSlice_at shardCode_ok (i := 380) rfl

theorem code_7549 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7549]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8933],
          srcs := [PTX.Opnd.reg 8925, PTX.Opnd.reg 8932] } } :=
  codeSlice_at shardCode_ok (i := 381) rfl

theorem code_7550 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7550]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8934],
          srcs := [PTX.Opnd.reg 1565, PTX.Opnd.reg 1566] } } :=
  codeSlice_at shardCode_ok (i := 382) rfl

theorem code_7551 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7551]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8935],
          srcs := [PTX.Opnd.reg 8927, PTX.Opnd.reg 8934] } } :=
  codeSlice_at shardCode_ok (i := 383) rfl

theorem code_7552 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7552]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8936],
          srcs := [PTX.Opnd.reg 1567, PTX.Opnd.reg 1568] } } :=
  codeSlice_at shardCode_ok (i := 384) rfl

theorem code_7553 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7553]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8937],
          srcs := [PTX.Opnd.reg 8929, PTX.Opnd.reg 8936] } } :=
  codeSlice_at shardCode_ok (i := 385) rfl

theorem code_7554 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7554]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8938],
          srcs := [PTX.Opnd.reg 1569, PTX.Opnd.reg 1570] } } :=
  codeSlice_at shardCode_ok (i := 386) rfl

theorem code_7555 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7555]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8939],
          srcs := [PTX.Opnd.reg 8931, PTX.Opnd.reg 8938] } } :=
  codeSlice_at shardCode_ok (i := 387) rfl

theorem code_7556 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7556]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8940],
          srcs := [PTX.Opnd.reg 1571, PTX.Opnd.reg 1572] } } :=
  codeSlice_at shardCode_ok (i := 388) rfl

theorem code_7557 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7557]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8941],
          srcs := [PTX.Opnd.reg 8933, PTX.Opnd.reg 8940] } } :=
  codeSlice_at shardCode_ok (i := 389) rfl

theorem code_7558 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7558]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8942],
          srcs := [PTX.Opnd.reg 5164, PTX.Opnd.reg 5167] } } :=
  codeSlice_at shardCode_ok (i := 390) rfl

theorem code_7559 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7559]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8943],
          srcs := [PTX.Opnd.reg 8935, PTX.Opnd.reg 8942] } } :=
  codeSlice_at shardCode_ok (i := 391) rfl

theorem code_7560 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7560]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8944],
          srcs := [PTX.Opnd.reg 5170, PTX.Opnd.reg 5173] } } :=
  codeSlice_at shardCode_ok (i := 392) rfl

theorem code_7561 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7561]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8945],
          srcs := [PTX.Opnd.reg 8937, PTX.Opnd.reg 8944] } } :=
  codeSlice_at shardCode_ok (i := 393) rfl

theorem code_7562 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7562]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8946],
          srcs := [PTX.Opnd.reg 1573, PTX.Opnd.reg 1574] } } :=
  codeSlice_at shardCode_ok (i := 394) rfl

theorem code_7563 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7563]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8947],
          srcs := [PTX.Opnd.reg 8939, PTX.Opnd.reg 8946] } } :=
  codeSlice_at shardCode_ok (i := 395) rfl

theorem code_7564 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7564]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8948],
          srcs := [PTX.Opnd.reg 1575, PTX.Opnd.reg 1576] } } :=
  codeSlice_at shardCode_ok (i := 396) rfl

theorem code_7565 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7565]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8949],
          srcs := [PTX.Opnd.reg 8941, PTX.Opnd.reg 8948] } } :=
  codeSlice_at shardCode_ok (i := 397) rfl

theorem code_7566 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7566]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8950],
          srcs := [PTX.Opnd.reg 1577, PTX.Opnd.reg 1578] } } :=
  codeSlice_at shardCode_ok (i := 398) rfl

theorem code_7567 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7567]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8951],
          srcs := [PTX.Opnd.reg 8943, PTX.Opnd.reg 8950] } } :=
  codeSlice_at shardCode_ok (i := 399) rfl

theorem code_7568 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7568]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8952],
          srcs := [PTX.Opnd.reg 1579, PTX.Opnd.reg 1580] } } :=
  codeSlice_at shardCode_ok (i := 400) (by kernel_rfl)

theorem code_7569 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7569]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8953],
          srcs := [PTX.Opnd.reg 8945, PTX.Opnd.reg 8952] } } :=
  codeSlice_at shardCode_ok (i := 401) (by kernel_rfl)

theorem code_7570 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7570]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8954],
          srcs := [PTX.Opnd.reg 1581, PTX.Opnd.reg 1582] } } :=
  codeSlice_at shardCode_ok (i := 402) (by kernel_rfl)

theorem code_7571 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7571]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8955],
          srcs := [PTX.Opnd.reg 8947, PTX.Opnd.reg 8954] } } :=
  codeSlice_at shardCode_ok (i := 403) (by kernel_rfl)

theorem code_7572 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7572]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8956],
          srcs := [PTX.Opnd.reg 1583, PTX.Opnd.reg 1584] } } :=
  codeSlice_at shardCode_ok (i := 404) (by kernel_rfl)

theorem code_7573 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7573]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8957],
          srcs := [PTX.Opnd.reg 8949, PTX.Opnd.reg 8956] } } :=
  codeSlice_at shardCode_ok (i := 405) (by kernel_rfl)

theorem code_7574 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7574]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8958],
          srcs := [PTX.Opnd.reg 1585, PTX.Opnd.reg 1586] } } :=
  codeSlice_at shardCode_ok (i := 406) (by kernel_rfl)

theorem code_7575 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7575]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8959],
          srcs := [PTX.Opnd.reg 8951, PTX.Opnd.reg 8958] } } :=
  codeSlice_at shardCode_ok (i := 407) (by kernel_rfl)

theorem code_7576 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7576]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8960],
          srcs := [PTX.Opnd.reg 1587, PTX.Opnd.reg 1588] } } :=
  codeSlice_at shardCode_ok (i := 408) (by kernel_rfl)

theorem code_7577 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7577]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8961],
          srcs := [PTX.Opnd.reg 8953, PTX.Opnd.reg 8960] } } :=
  codeSlice_at shardCode_ok (i := 409) (by kernel_rfl)

theorem code_7578 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7578]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8962],
          srcs := [PTX.Opnd.reg 1589, PTX.Opnd.reg 1590] } } :=
  codeSlice_at shardCode_ok (i := 410) (by kernel_rfl)

theorem code_7579 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7579]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8963],
          srcs := [PTX.Opnd.reg 8955, PTX.Opnd.reg 8962] } } :=
  codeSlice_at shardCode_ok (i := 411) (by kernel_rfl)

theorem code_7580 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7580]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8964],
          srcs := [PTX.Opnd.reg 1591, PTX.Opnd.reg 1592] } } :=
  codeSlice_at shardCode_ok (i := 412) (by kernel_rfl)

theorem code_7581 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7581]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8965],
          srcs := [PTX.Opnd.reg 8957, PTX.Opnd.reg 8964] } } :=
  codeSlice_at shardCode_ok (i := 413) (by kernel_rfl)

theorem code_7582 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7582]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8966],
          srcs := [PTX.Opnd.reg 1593, PTX.Opnd.reg 1594] } } :=
  codeSlice_at shardCode_ok (i := 414) (by kernel_rfl)

theorem code_7583 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7583]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8967],
          srcs := [PTX.Opnd.reg 8959, PTX.Opnd.reg 8966] } } :=
  codeSlice_at shardCode_ok (i := 415) (by kernel_rfl)

theorem code_7584 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7584]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8968],
          srcs := [PTX.Opnd.reg 1595, PTX.Opnd.reg 1596] } } :=
  codeSlice_at shardCode_ok (i := 416) (by kernel_rfl)

theorem code_7585 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7585]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8969],
          srcs := [PTX.Opnd.reg 8961, PTX.Opnd.reg 8968] } } :=
  codeSlice_at shardCode_ok (i := 417) (by kernel_rfl)

theorem code_7586 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7586]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8970],
          srcs := [PTX.Opnd.reg 1597, PTX.Opnd.reg 1598] } } :=
  codeSlice_at shardCode_ok (i := 418) (by kernel_rfl)

theorem code_7587 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7587]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8971],
          srcs := [PTX.Opnd.reg 8963, PTX.Opnd.reg 8970] } } :=
  codeSlice_at shardCode_ok (i := 419) (by kernel_rfl)

theorem code_7588 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7588]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8972],
          srcs := [PTX.Opnd.reg 1599, PTX.Opnd.reg 1600] } } :=
  codeSlice_at shardCode_ok (i := 420) (by kernel_rfl)

theorem code_7589 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7589]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8973],
          srcs := [PTX.Opnd.reg 8965, PTX.Opnd.reg 8972] } } :=
  codeSlice_at shardCode_ok (i := 421) (by kernel_rfl)

theorem code_7590 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7590]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8974],
          srcs := [PTX.Opnd.reg 1601, PTX.Opnd.reg 1602] } } :=
  codeSlice_at shardCode_ok (i := 422) (by kernel_rfl)

theorem code_7591 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7591]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8975],
          srcs := [PTX.Opnd.reg 8967, PTX.Opnd.reg 8974] } } :=
  codeSlice_at shardCode_ok (i := 423) (by kernel_rfl)

theorem code_7592 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7592]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8976],
          srcs := [PTX.Opnd.reg 1603, PTX.Opnd.reg 1604] } } :=
  codeSlice_at shardCode_ok (i := 424) (by kernel_rfl)

theorem code_7593 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7593]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8977],
          srcs := [PTX.Opnd.reg 8969, PTX.Opnd.reg 8976] } } :=
  codeSlice_at shardCode_ok (i := 425) (by kernel_rfl)

theorem code_7594 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7594]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8978],
          srcs := [PTX.Opnd.reg 8971, PTX.Opnd.reg 8973] } } :=
  codeSlice_at shardCode_ok (i := 426) (by kernel_rfl)

theorem code_7595 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7595]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8979],
          srcs := [PTX.Opnd.reg 8975, PTX.Opnd.reg 8977] } } :=
  codeSlice_at shardCode_ok (i := 427) (by kernel_rfl)

theorem code_7596 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7596]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8980],
          srcs := [PTX.Opnd.reg 8978, PTX.Opnd.reg 8979] } } :=
  codeSlice_at shardCode_ok (i := 428) (by kernel_rfl)

theorem code_7597 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7597]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5807, some 5808], srcs := [PTX.Opnd.reg 8980] } } :=
  codeSlice_at shardCode_ok (i := 429) (by kernel_rfl)

theorem code_7598 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7598]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 7257], srcs := [PTX.Opnd.reg 5807, PTX.Opnd.reg 5808] } } :=
  codeSlice_at shardCode_ok (i := 430) (by kernel_rfl)

theorem code_7599 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7599]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7253], srcs := [PTX.Opnd.reg 7253, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 431) (by kernel_rfl)

theorem code_7600 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7600]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7258], srcs := [PTX.Opnd.reg 7258, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 432) (by kernel_rfl)

theorem code_7601 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7601]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7254], srcs := [PTX.Opnd.reg 7254, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 433) (by kernel_rfl)

theorem code_7602 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7602]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 651], srcs := [PTX.Opnd.reg 7254, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 434) (by kernel_rfl)

theorem code_7603 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7603]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7255],
          srcs := [PTX.Opnd.reg 7256] } } :=
  codeSlice_at shardCode_ok (i := 435) (by kernel_rfl)

theorem code_7604 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7604]? = some
    { guard := some (651, false), op := PTX.Op.bra 6661 false } :=
  codeSlice_at shardCode_ok (i := 436) (by kernel_rfl)

theorem code_7605 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7605]? = some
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
                16gmemalign16o1i64div8_0_param_19" false, off := 0 }, dsts := [some 7151],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 437) (by kernel_rfl)

theorem code_7606 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7606]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 652],
          srcs := [PTX.Opnd.reg 1215, PTX.Opnd.reg 7151] } } :=
  codeSlice_at shardCode_ok (i := 438) (by kernel_rfl)

theorem code_7607 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7607]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 653], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 439) (by kernel_rfl)

theorem code_7608 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7608]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5809],
          srcs := [PTX.Opnd.imm 128, PTX.Opnd.imm 0, PTX.Opnd.reg 653] } } :=
  codeSlice_at shardCode_ok (i := 440) (by kernel_rfl)

theorem code_7609 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7609]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 5810],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.tid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 441) (by kernel_rfl)

theorem code_7610 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7610]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5811], srcs := [PTX.Opnd.reg 5810, PTX.Opnd.imm 127] } } :=
  codeSlice_at shardCode_ok (i := 442) (by kernel_rfl)

theorem code_7611 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7611]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5812], srcs := [PTX.Opnd.reg 5809, PTX.Opnd.reg 5811] } } :=
  codeSlice_at shardCode_ok (i := 443) (by kernel_rfl)

theorem code_7612 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7612]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5813], srcs := [PTX.Opnd.reg 5812, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 444) (by kernel_rfl)

theorem code_7613 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7613]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5814], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 5813] } } :=
  codeSlice_at shardCode_ok (i := 445) (by kernel_rfl)

theorem code_7614 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7614]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 5814 32, off := 368 }, dsts := [],
          srcs := [PTX.Opnd.reg 7257], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 446) (by kernel_rfl)

theorem code_7615 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7615]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 5814 32, off := 1392 }, dsts := [],
          srcs := [PTX.Opnd.reg 7256], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 447) (by kernel_rfl)

theorem code_7616 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7616]? = some
    { guard := none, op := PTX.Op.barArrive (PTX.Opnd.reg 5127) (PTX.Opnd.imm 64) true } :=
  codeSlice_at shardCode_ok (i := 448) (by kernel_rfl)

theorem code_7617 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7617]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7259],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 449) (by kernel_rfl)

theorem code_7618 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7618]? = some
    { guard := some (652, false), op := PTX.Op.bra 7622 false } :=
  codeSlice_at shardCode_ok (i := 450) (by kernel_rfl)

theorem code_7619 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7619]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 8981], srcs := [PTX.Opnd.reg 1215, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 451) (by kernel_rfl)

theorem code_7620 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7620]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 8982], srcs := [PTX.Opnd.reg 7506, PTX.Opnd.reg 8981] } } :=
  codeSlice_at shardCode_ok (i := 452) (by kernel_rfl)

theorem code_7621 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7621]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 8982 64, off := 0 }, dsts := [some 7259], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 453) (by kernel_rfl)

theorem code_7622 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7622]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.down),
          ty := some (PTX.DType.int (PTX.IType.b) 32), dsts := [some 5815],
          srcs := [PTX.Opnd.reg 7259, PTX.Opnd.imm 1, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 454) (by kernel_rfl)

theorem code_7623 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7623]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1605], srcs := [PTX.Opnd.reg 5815, PTX.Opnd.reg 7259] } } :=
  codeSlice_at shardCode_ok (i := 455) (by kernel_rfl)

theorem code_7624 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7624]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7262],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 456) (by kernel_rfl)

theorem code_7625 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7625]? = some
    { guard := some (441, false), op := PTX.Op.bra 7636 false } :=
  codeSlice_at shardCode_ok (i := 457) (by kernel_rfl)

theorem code_7626 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7626]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5816], srcs := [PTX.Opnd.reg 1605, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 458) (by kernel_rfl)

theorem code_7627 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7627]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 5817], srcs := [PTX.Opnd.reg 5816, PTX.Opnd.imm 24] } } :=
  codeSlice_at shardCode_ok (i := 459) (by kernel_rfl)

theorem code_7628 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7628]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5818], srcs := [PTX.Opnd.reg 1605, PTX.Opnd.reg 5817] } } :=
  codeSlice_at shardCode_ok (i := 460) (by kernel_rfl)

theorem code_7629 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7629]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5819], srcs := [PTX.Opnd.reg 5818, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 461) (by kernel_rfl)

theorem code_7630 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7630]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5820], srcs := [PTX.Opnd.reg 5818, PTX.Opnd.imm (-256)] } } :=
  codeSlice_at shardCode_ok (i := 462) (by kernel_rfl)

theorem code_7631 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7631]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 654],
          srcs := [PTX.Opnd.reg 1605, PTX.Opnd.reg 5820] } } :=
  codeSlice_at shardCode_ok (i := 463) (by kernel_rfl)

theorem code_7632 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7632]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 655],
          srcs := [PTX.Opnd.reg 1605, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 464) (by kernel_rfl)

theorem code_7633 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7633]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 656],
          srcs := [PTX.Opnd.reg 655, PTX.Opnd.reg 654] } } :=
  codeSlice_at shardCode_ok (i := 465) (by kernel_rfl)

theorem code_7634 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7634]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5821],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 656] } } :=
  codeSlice_at shardCode_ok (i := 466) (by kernel_rfl)

theorem code_7635 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7635]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7262], srcs := [PTX.Opnd.reg 5819, PTX.Opnd.reg 5821] } } :=
  codeSlice_at shardCode_ok (i := 467) (by kernel_rfl)

theorem code_7636 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7636]? = some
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
                16gmemalign16o1i64div8_0_param_17" false, off := 0 }, dsts := [some 7141],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 468) (by kernel_rfl)

theorem code_7637 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7637]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 657], srcs := [PTX.Opnd.reg 1215, PTX.Opnd.imm 15] } } :=
  codeSlice_at shardCode_ok (i := 469) (by kernel_rfl)

theorem code_7638 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7638]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 658], srcs := [PTX.Opnd.reg 1215, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 470) (by kernel_rfl)

theorem code_7639 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7639]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 659], srcs := [PTX.Opnd.reg 1215, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 471) (by kernel_rfl)

theorem code_7640 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7640]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 660], srcs := [PTX.Opnd.reg 1215, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 472) (by kernel_rfl)

theorem code_7641 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7641]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 661], srcs := [PTX.Opnd.reg 1215, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 473) (by kernel_rfl)

theorem code_7642 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7642]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 5822], srcs := [PTX.Opnd.reg 7262, PTX.Opnd.imm 1, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 474) (by kernel_rfl)

theorem code_7643 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7643]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5823],
          srcs := [PTX.Opnd.imm 0, PTX.Opnd.reg 5822, PTX.Opnd.reg 661] } } :=
  codeSlice_at shardCode_ok (i := 475) (by kernel_rfl)

theorem code_7644 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7644]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5824], srcs := [PTX.Opnd.reg 5823, PTX.Opnd.reg 7262] } } :=
  codeSlice_at shardCode_ok (i := 476) (by kernel_rfl)

theorem code_7645 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7645]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 5825], srcs := [PTX.Opnd.reg 5824, PTX.Opnd.imm 2, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 477) (by kernel_rfl)

theorem code_7646 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7646]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5826],
          srcs := [PTX.Opnd.reg 5825, PTX.Opnd.imm 0, PTX.Opnd.reg 660] } } :=
  codeSlice_at shardCode_ok (i := 478) (by kernel_rfl)

theorem code_7647 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7647]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5827], srcs := [PTX.Opnd.reg 5824, PTX.Opnd.reg 5826] } } :=
  codeSlice_at shardCode_ok (i := 479) (by kernel_rfl)

theorem code_7648 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7648]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 5828], srcs := [PTX.Opnd.reg 5827, PTX.Opnd.imm 4, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 480) (by kernel_rfl)

theorem code_7649 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7649]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5829],
          srcs := [PTX.Opnd.reg 5828, PTX.Opnd.imm 0, PTX.Opnd.reg 659] } } :=
  codeSlice_at shardCode_ok (i := 481) (by kernel_rfl)

theorem code_7650 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7650]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5830], srcs := [PTX.Opnd.reg 5827, PTX.Opnd.reg 5829] } } :=
  codeSlice_at shardCode_ok (i := 482) (by kernel_rfl)

theorem code_7651 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7651]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 5831], srcs := [PTX.Opnd.reg 5830, PTX.Opnd.imm 8, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 483) (by kernel_rfl)

theorem code_7652 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7652]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5832],
          srcs := [PTX.Opnd.reg 5831, PTX.Opnd.imm 0, PTX.Opnd.reg 658] } } :=
  codeSlice_at shardCode_ok (i := 484) (by kernel_rfl)

theorem code_7653 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7653]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5833], srcs := [PTX.Opnd.reg 5830, PTX.Opnd.reg 5832] } } :=
  codeSlice_at shardCode_ok (i := 485) (by kernel_rfl)

theorem code_7654 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7654]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 5834], srcs := [PTX.Opnd.reg 5833, PTX.Opnd.imm 16, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 486) (by kernel_rfl)

theorem code_7655 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7655]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5835],
          srcs := [PTX.Opnd.reg 5834, PTX.Opnd.imm 0, PTX.Opnd.reg 657] } } :=
  codeSlice_at shardCode_ok (i := 487) (by kernel_rfl)

theorem code_7656 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7656]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7263], srcs := [PTX.Opnd.reg 5833, PTX.Opnd.reg 5835] } } :=
  codeSlice_at shardCode_ok (i := 488) (by kernel_rfl)

theorem code_7657 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7657]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 7264], srcs := [PTX.Opnd.reg 7263, PTX.Opnd.imm 31, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 489) (by kernel_rfl)

theorem code_7658 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7658]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7266], srcs := [PTX.Opnd.reg 7264, PTX.Opnd.reg 7141] } } :=
  codeSlice_at shardCode_ok (i := 490) (by kernel_rfl)

theorem code_7659 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7659]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 1606],
          srcs :=
            [PTX.Opnd.sreg { name := PTX.SRegName.ctaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 491) (by kernel_rfl)

theorem code_7660 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7660]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 662],
          srcs := [PTX.Opnd.reg 7266, PTX.Opnd.reg 1606] } } :=
  codeSlice_at shardCode_ok (i := 492) (by kernel_rfl)

theorem code_7661 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7661]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7265],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 493) (by kernel_rfl)

theorem code_7662 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7662]? = some
    { guard := some (662, false), op := PTX.Op.bra 7720 false } :=
  codeSlice_at shardCode_ok (i := 494) (by kernel_rfl)

theorem code_7663 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7663]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1607], srcs := [PTX.Opnd.reg 1606, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 495) (by kernel_rfl)

theorem code_7664 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7664]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7265],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 496) (by kernel_rfl)

theorem code_7665 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7665]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7260],
          srcs := [PTX.Opnd.reg 7266] } } :=
  codeSlice_at shardCode_ok (i := 497) (by kernel_rfl)

theorem code_7666 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7666]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1608], srcs := [PTX.Opnd.reg 7265, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 498) (by kernel_rfl)

theorem code_7667 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7667]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ge) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 663],
          srcs := [PTX.Opnd.reg 1608, PTX.Opnd.reg 7151] } } :=
  codeSlice_at shardCode_ok (i := 499) (by kernel_rfl)

theorem code_7668 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7668]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.min false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7265], srcs := [PTX.Opnd.reg 1608, PTX.Opnd.reg 7151] } } :=
  codeSlice_at shardCode_ok (i := 500) (by kernel_rfl)

theorem code_7669 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7669]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7266],
          srcs := [PTX.Opnd.reg 1607] } } :=
  codeSlice_at shardCode_ok (i := 501) (by kernel_rfl)

theorem code_7670 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7670]? = some
    { guard := some (663, false), op := PTX.Op.bra 7717 false } :=
  codeSlice_at shardCode_ok (i := 502) (by kernel_rfl)

theorem code_7671 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7671]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1609], srcs := [PTX.Opnd.reg 1608, PTX.Opnd.reg 1215] } } :=
  codeSlice_at shardCode_ok (i := 503) (by kernel_rfl)

theorem code_7672 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7672]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 664],
          srcs := [PTX.Opnd.reg 1609, PTX.Opnd.reg 7151] } } :=
  codeSlice_at shardCode_ok (i := 504) (by kernel_rfl)

theorem code_7673 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7673]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7261],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 505) (by kernel_rfl)

theorem code_7674 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7674]? = some
    { guard := some (664, false), op := PTX.Op.bra 7678 false } :=
  codeSlice_at shardCode_ok (i := 506) (by kernel_rfl)

theorem code_7675 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7675]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 8983], srcs := [PTX.Opnd.reg 1609, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 507) (by kernel_rfl)

theorem code_7676 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7676]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 8984], srcs := [PTX.Opnd.reg 7506, PTX.Opnd.reg 8983] } } :=
  codeSlice_at shardCode_ok (i := 508) (by kernel_rfl)

theorem code_7677 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7677]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 8984 64, off := 0 }, dsts := [some 7261], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 509) (by kernel_rfl)

theorem code_7678 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7678]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 665], srcs := [PTX.Opnd.reg 1215, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 510) (by kernel_rfl)

theorem code_7679 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7679]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.down),
          ty := some (PTX.DType.int (PTX.IType.b) 32), dsts := [some 5836],
          srcs := [PTX.Opnd.reg 7261, PTX.Opnd.imm 1, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 511) (by kernel_rfl)

end PTX.Kernels.TmlFa4Fwd.Flow

-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.RmsNorm.Proof.Cert.Shard1

@[expose] public section

namespace PTX.Kernels.RmsNorm.Proof.Cert
open PTX PTX.V5.Cert PTX.Kernels.RmsNorm.Proof.Shard1

theorem code_store_7 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_store_7]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 334 64, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 269, PTX.Opnd.reg 270, PTX.Opnd.reg 271, PTX.Opnd.reg 272],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 0) rfl

theorem code_bar_2 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_bar_2]? = some
    ({ guard := none, op := PTX.Op.barSyncN (PTX.Opnd.reg 273) (PTX.Opnd.reg 154) true }) :=
  codeTable_at siteTable_ok (i := 1) rfl

theorem code_exit_0 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_exit_0]? = some
    ({ guard := none, op := PTX.Op.ret }) :=
  codeTable_at siteTable_ok (i := 2) rfl

abbrev pc_path_entry_28b : Nat := 256
def path_entry_28b : List (Nat × Instr) := [(256,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 249],
            srcs := [PTX.Opnd.reg 250] } }), (257,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 251],
            srcs := [PTX.Opnd.reg 252] } }), (258,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 323],
            srcs := [PTX.Opnd.reg 237, PTX.Opnd.reg 239] } }), (259,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 324],
            srcs := [PTX.Opnd.reg 226, PTX.Opnd.reg 227] } }), (260,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rz), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 322],
            srcs := [PTX.Opnd.reg 323, PTX.Opnd.reg 324] } }), (261,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
            dsts := [some 253, some 254], srcs := [PTX.Opnd.reg 322] } }), (262,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 262],
            srcs := [PTX.Opnd.reg 253] } }), (263,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 261],
            srcs := [PTX.Opnd.reg 254] } }), (264,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 326],
            srcs := [PTX.Opnd.reg 241, PTX.Opnd.reg 243] } }), (265,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 327],
            srcs := [PTX.Opnd.reg 229, PTX.Opnd.reg 230] } }), (266,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rz), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 325],
            srcs := [PTX.Opnd.reg 326, PTX.Opnd.reg 327] } }), (267,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
            dsts := [some 255, some 256], srcs := [PTX.Opnd.reg 325] } }), (268,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 264],
            srcs := [PTX.Opnd.reg 255] } }), (269,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 263],
            srcs := [PTX.Opnd.reg 256] } }), (270,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 329],
            srcs := [PTX.Opnd.reg 245, PTX.Opnd.reg 247] } }), (271,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 330],
            srcs := [PTX.Opnd.reg 232, PTX.Opnd.reg 233] } }), (272,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rz), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 328],
            srcs := [PTX.Opnd.reg 329, PTX.Opnd.reg 330] } }), (273,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
            dsts := [some 257, some 258], srcs := [PTX.Opnd.reg 328] } }), (274,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 266],
            srcs := [PTX.Opnd.reg 257] } }), (275,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 265],
            srcs := [PTX.Opnd.reg 258] } }), (276,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 332],
            srcs := [PTX.Opnd.reg 249, PTX.Opnd.reg 251] } }), (277,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 333],
            srcs := [PTX.Opnd.reg 235, PTX.Opnd.reg 236] } }), (278,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rz), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 331],
            srcs := [PTX.Opnd.reg 332, PTX.Opnd.reg 333] } }), (279,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
            dsts := [some 259, some 260], srcs := [PTX.Opnd.reg 331] } }), (280,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 268],
            srcs := [PTX.Opnd.reg 259] } }), (281,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 267],
            srcs := [PTX.Opnd.reg 260] } }), (282,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
            src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
            sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
            pack := false, d := 269, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 261, PTX.Opnd.reg 262] } }), (283,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
            src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
            sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
            pack := false, d := 270, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 263, PTX.Opnd.reg 264] } }), (284,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
            src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
            sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
            pack := false, d := 271, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 265, PTX.Opnd.reg 266] } }), (285,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
            src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
            sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
            pack := false, d := 272, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 267, PTX.Opnd.reg 268] } }), (286,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
            dsts := [some 334], srcs := [PTX.Opnd.reg 312, PTX.Opnd.imm 4096] } })]
theorem path_entry_28b_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_28b :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [256, 257, 258, 259, 260, 261, 262, 263,
        264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281,
        282, 283, 284, 285, 286]) (by kernel_rfl)

abbrev pc_path_entry_29 : Nat := 288
def path_entry_29 : List (Nat × Instr) := [(288,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 273],
            srcs := [PTX.Opnd.imm 1] } })]
theorem path_entry_29_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_29 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [288]) (by kernel_rfl)

abbrev pc_path_entry_30 : Nat := 290
def path_entry_30 : List (Nat × Instr) := [(290,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
            dsts := [some 280], srcs := [PTX.Opnd.reg 280, PTX.Opnd.imm 152] } }), (291,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
            dsts := [some 279], srcs := [PTX.Opnd.reg 279, PTX.Opnd.imm 622592] } }), (292,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
            sat := false, dsts := [some 7], srcs := [PTX.Opnd.reg 280, PTX.Opnd.reg 45] } }), (293,
      { guard := some (7, false), op := PTX.Op.bra 26 false })]
theorem path_entry_30_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_30 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [290, 291, 292, 293]) (by kernel_rfl)

end PTX.Kernels.RmsNorm.Proof.Cert

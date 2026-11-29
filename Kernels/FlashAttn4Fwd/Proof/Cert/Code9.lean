-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Cert.Shard9

@[expose] public section

set_option linter.style.longLine false

namespace PTX.Kernels.FlashAttn4Fwd.Flow
open PTX PTX.V5.Cert PTX.Kernels.FlashAttn4Fwd.Proof.Shard9

theorem code_4608 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4608]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5203],
          srcs := [PTX.Opnd.reg 3588, PTX.Opnd.reg 3589] } }) :=
  codeSlice_at shardCode_ok (i := 0) rfl

theorem code_4609 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4609]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5204],
          srcs := [PTX.Opnd.reg 3586, PTX.Opnd.reg 3587] } }) :=
  codeSlice_at shardCode_ok (i := 1) rfl

theorem code_4610 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4610]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5205],
          srcs := [PTX.Opnd.reg 3584, PTX.Opnd.reg 3585] } }) :=
  codeSlice_at shardCode_ok (i := 2) rfl

theorem code_4611 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4611]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5206],
          srcs := [PTX.Opnd.reg 3582, PTX.Opnd.reg 3583] } }) :=
  codeSlice_at shardCode_ok (i := 3) rfl

theorem code_4612 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4612]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5207],
          srcs := [PTX.Opnd.reg 3580, PTX.Opnd.reg 3581] } }) :=
  codeSlice_at shardCode_ok (i := 4) rfl

theorem code_4613 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4613]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5208],
          srcs := [PTX.Opnd.reg 5207, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 5) rfl

theorem code_4614 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4614]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5209],
          srcs := [PTX.Opnd.reg 5206, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 6) rfl

theorem code_4615 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4615]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5210],
          srcs := [PTX.Opnd.reg 5205, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 7) rfl

theorem code_4616 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4616]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5211],
          srcs := [PTX.Opnd.reg 5204, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 8) rfl

theorem code_4617 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4617]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5212],
          srcs := [PTX.Opnd.reg 5203, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 9) rfl

theorem code_4618 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4618]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5213],
          srcs := [PTX.Opnd.reg 5202, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 10) rfl

theorem code_4619 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4619]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5214],
          srcs := [PTX.Opnd.reg 5201, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 11) rfl

theorem code_4620 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4620]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5215],
          srcs := [PTX.Opnd.reg 5200, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 12) rfl

theorem code_4621 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4621]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3596, some 3597], srcs := [PTX.Opnd.reg 5215] } }) :=
  codeSlice_at shardCode_ok (i := 13) rfl

theorem code_4622 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4622]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3598, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3597, PTX.Opnd.reg 3596] } }) :=
  codeSlice_at shardCode_ok (i := 14) rfl

theorem code_4623 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4623]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3599, some 3600], srcs := [PTX.Opnd.reg 5214] } }) :=
  codeSlice_at shardCode_ok (i := 15) rfl

theorem code_4624 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4624]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3601, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3600, PTX.Opnd.reg 3599] } }) :=
  codeSlice_at shardCode_ok (i := 16) rfl

theorem code_4625 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4625]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3602, some 3603], srcs := [PTX.Opnd.reg 5213] } }) :=
  codeSlice_at shardCode_ok (i := 17) rfl

theorem code_4626 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4626]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3604, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3603, PTX.Opnd.reg 3602] } }) :=
  codeSlice_at shardCode_ok (i := 18) rfl

theorem code_4627 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4627]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3605, some 3606], srcs := [PTX.Opnd.reg 5212] } }) :=
  codeSlice_at shardCode_ok (i := 19) rfl

theorem code_4628 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4628]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3607, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3606, PTX.Opnd.reg 3605] } }) :=
  codeSlice_at shardCode_ok (i := 20) rfl

theorem code_4629 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4629]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3608, some 3609], srcs := [PTX.Opnd.reg 5211] } }) :=
  codeSlice_at shardCode_ok (i := 21) rfl

theorem code_4630 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4630]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3610, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3609, PTX.Opnd.reg 3608] } }) :=
  codeSlice_at shardCode_ok (i := 22) rfl

theorem code_4631 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4631]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3611, some 3612], srcs := [PTX.Opnd.reg 5210] } }) :=
  codeSlice_at shardCode_ok (i := 23) rfl

theorem code_4632 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4632]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3613, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3612, PTX.Opnd.reg 3611] } }) :=
  codeSlice_at shardCode_ok (i := 24) rfl

theorem code_4633 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4633]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3614, some 3615], srcs := [PTX.Opnd.reg 5209] } }) :=
  codeSlice_at shardCode_ok (i := 25) rfl

theorem code_4634 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4634]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3616, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3615, PTX.Opnd.reg 3614] } }) :=
  codeSlice_at shardCode_ok (i := 26) rfl

theorem code_4635 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4635]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3617, some 3618], srcs := [PTX.Opnd.reg 5208] } }) :=
  codeSlice_at shardCode_ok (i := 27) rfl

theorem code_4636 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4636]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3619, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3618, PTX.Opnd.reg 3617] } }) :=
  codeSlice_at shardCode_ok (i := 28) rfl

theorem code_4637 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4637]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 626 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 3619, PTX.Opnd.reg 3616, PTX.Opnd.reg 3613, PTX.Opnd.reg 3610],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 0) rfl

theorem code_4638 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4638]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 652 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 3607, PTX.Opnd.reg 3604, PTX.Opnd.reg 3601, PTX.Opnd.reg 3598],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 1) rfl

theorem code_4639 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4639]? = some (
    { guard := none,
      op := PTX.Op.tcLd [3620, 3621, 3622, 3623, 3624, 3625, 3626, 3627, 3628, 3629, 3630, 3631,
          3632, 3633, 3634, 3635] 638 (PTX.TcShape.s32x32b) none }) :=
  codeTable_at siteTable_ok (i := 2) rfl

theorem code_4640 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4640]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5216],
          srcs := [PTX.Opnd.reg 3634, PTX.Opnd.reg 3635] } }) :=
  codeSlice_at shardCode_ok (i := 32) rfl

theorem code_4641 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4641]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5217],
          srcs := [PTX.Opnd.reg 3632, PTX.Opnd.reg 3633] } }) :=
  codeSlice_at shardCode_ok (i := 33) rfl

theorem code_4642 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4642]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5218],
          srcs := [PTX.Opnd.reg 3630, PTX.Opnd.reg 3631] } }) :=
  codeSlice_at shardCode_ok (i := 34) rfl

theorem code_4643 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4643]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5219],
          srcs := [PTX.Opnd.reg 3628, PTX.Opnd.reg 3629] } }) :=
  codeSlice_at shardCode_ok (i := 35) rfl

theorem code_4644 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4644]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5220],
          srcs := [PTX.Opnd.reg 3626, PTX.Opnd.reg 3627] } }) :=
  codeSlice_at shardCode_ok (i := 36) rfl

theorem code_4645 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4645]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5221],
          srcs := [PTX.Opnd.reg 3624, PTX.Opnd.reg 3625] } }) :=
  codeSlice_at shardCode_ok (i := 37) rfl

theorem code_4646 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4646]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5222],
          srcs := [PTX.Opnd.reg 3622, PTX.Opnd.reg 3623] } }) :=
  codeSlice_at shardCode_ok (i := 38) rfl

theorem code_4647 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4647]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5223],
          srcs := [PTX.Opnd.reg 3620, PTX.Opnd.reg 3621] } }) :=
  codeSlice_at shardCode_ok (i := 39) rfl

theorem code_4648 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4648]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5224],
          srcs := [PTX.Opnd.reg 5223, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 40) rfl

theorem code_4649 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4649]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5225],
          srcs := [PTX.Opnd.reg 5222, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 41) rfl

theorem code_4650 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4650]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5226],
          srcs := [PTX.Opnd.reg 5221, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 42) rfl

theorem code_4651 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4651]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5227],
          srcs := [PTX.Opnd.reg 5220, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 43) rfl

theorem code_4652 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4652]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5228],
          srcs := [PTX.Opnd.reg 5219, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 44) rfl

theorem code_4653 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4653]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5229],
          srcs := [PTX.Opnd.reg 5218, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 45) rfl

theorem code_4654 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4654]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5230],
          srcs := [PTX.Opnd.reg 5217, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 46) rfl

theorem code_4655 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4655]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5231],
          srcs := [PTX.Opnd.reg 5216, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 47) rfl

theorem code_4656 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4656]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3636, some 3637], srcs := [PTX.Opnd.reg 5231] } }) :=
  codeSlice_at shardCode_ok (i := 48) rfl

theorem code_4657 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4657]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3638, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3637, PTX.Opnd.reg 3636] } }) :=
  codeSlice_at shardCode_ok (i := 49) rfl

theorem code_4658 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4658]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3639, some 3640], srcs := [PTX.Opnd.reg 5230] } }) :=
  codeSlice_at shardCode_ok (i := 50) rfl

theorem code_4659 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4659]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3641, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3640, PTX.Opnd.reg 3639] } }) :=
  codeSlice_at shardCode_ok (i := 51) rfl

theorem code_4660 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4660]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3642, some 3643], srcs := [PTX.Opnd.reg 5229] } }) :=
  codeSlice_at shardCode_ok (i := 52) rfl

theorem code_4661 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4661]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3644, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3643, PTX.Opnd.reg 3642] } }) :=
  codeSlice_at shardCode_ok (i := 53) rfl

theorem code_4662 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4662]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3645, some 3646], srcs := [PTX.Opnd.reg 5228] } }) :=
  codeSlice_at shardCode_ok (i := 54) rfl

theorem code_4663 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4663]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3647, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3646, PTX.Opnd.reg 3645] } }) :=
  codeSlice_at shardCode_ok (i := 55) rfl

theorem code_4664 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4664]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3648, some 3649], srcs := [PTX.Opnd.reg 5227] } }) :=
  codeSlice_at shardCode_ok (i := 56) rfl

theorem code_4665 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4665]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3650, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3649, PTX.Opnd.reg 3648] } }) :=
  codeSlice_at shardCode_ok (i := 57) rfl

theorem code_4666 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4666]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3651, some 3652], srcs := [PTX.Opnd.reg 5226] } }) :=
  codeSlice_at shardCode_ok (i := 58) rfl

theorem code_4667 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4667]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3653, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3652, PTX.Opnd.reg 3651] } }) :=
  codeSlice_at shardCode_ok (i := 59) rfl

theorem code_4668 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4668]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3654, some 3655], srcs := [PTX.Opnd.reg 5225] } }) :=
  codeSlice_at shardCode_ok (i := 60) rfl

theorem code_4669 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4669]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3656, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3655, PTX.Opnd.reg 3654] } }) :=
  codeSlice_at shardCode_ok (i := 61) rfl

theorem code_4670 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4670]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3657, some 3658], srcs := [PTX.Opnd.reg 5224] } }) :=
  codeSlice_at shardCode_ok (i := 62) rfl

theorem code_4671 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4671]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3659, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3658, PTX.Opnd.reg 3657] } }) :=
  codeSlice_at shardCode_ok (i := 63) rfl

theorem code_4672 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4672]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 653 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 3659, PTX.Opnd.reg 3656, PTX.Opnd.reg 3653, PTX.Opnd.reg 3650],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 3) rfl

theorem code_4673 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4673]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 654 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 3647, PTX.Opnd.reg 3644, PTX.Opnd.reg 3641, PTX.Opnd.reg 3638],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 4) rfl

theorem code_4674 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4674]? = some (
    { guard := none,
      op := PTX.Op.tcLd [3660, 3661, 3662, 3663, 3664, 3665, 3666, 3667, 3668, 3669, 3670, 3671,
          3672, 3673, 3674, 3675] 639 (PTX.TcShape.s32x32b) none }) :=
  codeTable_at siteTable_ok (i := 5) rfl

theorem code_4675 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4675]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5232],
          srcs := [PTX.Opnd.reg 3674, PTX.Opnd.reg 3675] } }) :=
  codeSlice_at shardCode_ok (i := 67) rfl

theorem code_4676 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4676]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5233],
          srcs := [PTX.Opnd.reg 3672, PTX.Opnd.reg 3673] } }) :=
  codeSlice_at shardCode_ok (i := 68) rfl

theorem code_4677 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4677]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5234],
          srcs := [PTX.Opnd.reg 3670, PTX.Opnd.reg 3671] } }) :=
  codeSlice_at shardCode_ok (i := 69) rfl

theorem code_4678 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4678]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5235],
          srcs := [PTX.Opnd.reg 3668, PTX.Opnd.reg 3669] } }) :=
  codeSlice_at shardCode_ok (i := 70) rfl

theorem code_4679 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4679]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5236],
          srcs := [PTX.Opnd.reg 3666, PTX.Opnd.reg 3667] } }) :=
  codeSlice_at shardCode_ok (i := 71) rfl

theorem code_4680 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4680]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5237],
          srcs := [PTX.Opnd.reg 3664, PTX.Opnd.reg 3665] } }) :=
  codeSlice_at shardCode_ok (i := 72) rfl

theorem code_4681 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4681]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5238],
          srcs := [PTX.Opnd.reg 3662, PTX.Opnd.reg 3663] } }) :=
  codeSlice_at shardCode_ok (i := 73) rfl

theorem code_4682 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4682]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5239],
          srcs := [PTX.Opnd.reg 3660, PTX.Opnd.reg 3661] } }) :=
  codeSlice_at shardCode_ok (i := 74) rfl

theorem code_4683 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4683]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5240],
          srcs := [PTX.Opnd.reg 5239, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 75) rfl

theorem code_4684 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4684]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5241],
          srcs := [PTX.Opnd.reg 5238, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 76) rfl

theorem code_4685 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4685]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5242],
          srcs := [PTX.Opnd.reg 5237, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 77) rfl

theorem code_4686 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4686]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5243],
          srcs := [PTX.Opnd.reg 5236, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 78) rfl

theorem code_4687 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4687]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5244],
          srcs := [PTX.Opnd.reg 5235, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 79) rfl

theorem code_4688 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4688]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5245],
          srcs := [PTX.Opnd.reg 5234, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 80) rfl

theorem code_4689 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4689]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5246],
          srcs := [PTX.Opnd.reg 5233, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 81) rfl

theorem code_4690 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4690]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5247],
          srcs := [PTX.Opnd.reg 5232, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 82) rfl

theorem code_4691 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4691]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3676, some 3677], srcs := [PTX.Opnd.reg 5247] } }) :=
  codeSlice_at shardCode_ok (i := 83) rfl

theorem code_4692 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4692]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3678, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3677, PTX.Opnd.reg 3676] } }) :=
  codeSlice_at shardCode_ok (i := 84) rfl

theorem code_4693 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4693]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3679, some 3680], srcs := [PTX.Opnd.reg 5246] } }) :=
  codeSlice_at shardCode_ok (i := 85) rfl

theorem code_4694 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4694]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3681, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3680, PTX.Opnd.reg 3679] } }) :=
  codeSlice_at shardCode_ok (i := 86) rfl

theorem code_4695 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4695]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3682, some 3683], srcs := [PTX.Opnd.reg 5245] } }) :=
  codeSlice_at shardCode_ok (i := 87) rfl

theorem code_4696 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4696]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3684, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3683, PTX.Opnd.reg 3682] } }) :=
  codeSlice_at shardCode_ok (i := 88) rfl

theorem code_4697 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4697]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3685, some 3686], srcs := [PTX.Opnd.reg 5244] } }) :=
  codeSlice_at shardCode_ok (i := 89) rfl

theorem code_4698 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4698]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3687, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3686, PTX.Opnd.reg 3685] } }) :=
  codeSlice_at shardCode_ok (i := 90) rfl

theorem code_4699 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4699]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3688, some 3689], srcs := [PTX.Opnd.reg 5243] } }) :=
  codeSlice_at shardCode_ok (i := 91) rfl

theorem code_4700 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4700]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3690, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3689, PTX.Opnd.reg 3688] } }) :=
  codeSlice_at shardCode_ok (i := 92) rfl

theorem code_4701 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4701]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3691, some 3692], srcs := [PTX.Opnd.reg 5242] } }) :=
  codeSlice_at shardCode_ok (i := 93) rfl

theorem code_4702 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4702]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3693, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3692, PTX.Opnd.reg 3691] } }) :=
  codeSlice_at shardCode_ok (i := 94) rfl

theorem code_4703 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4703]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3694, some 3695], srcs := [PTX.Opnd.reg 5241] } }) :=
  codeSlice_at shardCode_ok (i := 95) rfl

theorem code_4704 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4704]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3696, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3695, PTX.Opnd.reg 3694] } }) :=
  codeSlice_at shardCode_ok (i := 96) rfl

theorem code_4705 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4705]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3697, some 3698], srcs := [PTX.Opnd.reg 5240] } }) :=
  codeSlice_at shardCode_ok (i := 97) rfl

theorem code_4706 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4706]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3699, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3698, PTX.Opnd.reg 3697] } }) :=
  codeSlice_at shardCode_ok (i := 98) rfl

theorem code_4707 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4707]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 655 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 3699, PTX.Opnd.reg 3696, PTX.Opnd.reg 3693, PTX.Opnd.reg 3690],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 6) rfl

theorem code_4708 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4708]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 656 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 3687, PTX.Opnd.reg 3684, PTX.Opnd.reg 3681, PTX.Opnd.reg 3678],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 7) rfl

theorem code_4709 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4709]? = some (
    { guard := none,
      op := PTX.Op.tcLd [3700, 3701, 3702, 3703, 3704, 3705, 3706, 3707, 3708, 3709, 3710, 3711,
          3712, 3713, 3714, 3715] 640 (PTX.TcShape.s32x32b) none }) :=
  codeTable_at siteTable_ok (i := 8) rfl

theorem code_4710 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4710]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5248],
          srcs := [PTX.Opnd.reg 3714, PTX.Opnd.reg 3715] } }) :=
  codeSlice_at shardCode_ok (i := 102) rfl

theorem code_4711 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4711]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5249],
          srcs := [PTX.Opnd.reg 3712, PTX.Opnd.reg 3713] } }) :=
  codeSlice_at shardCode_ok (i := 103) rfl

theorem code_4712 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4712]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5250],
          srcs := [PTX.Opnd.reg 3710, PTX.Opnd.reg 3711] } }) :=
  codeSlice_at shardCode_ok (i := 104) rfl

theorem code_4713 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4713]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5251],
          srcs := [PTX.Opnd.reg 3708, PTX.Opnd.reg 3709] } }) :=
  codeSlice_at shardCode_ok (i := 105) rfl

theorem code_4714 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4714]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5252],
          srcs := [PTX.Opnd.reg 3706, PTX.Opnd.reg 3707] } }) :=
  codeSlice_at shardCode_ok (i := 106) rfl

theorem code_4715 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4715]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5253],
          srcs := [PTX.Opnd.reg 3704, PTX.Opnd.reg 3705] } }) :=
  codeSlice_at shardCode_ok (i := 107) rfl

theorem code_4716 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4716]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5254],
          srcs := [PTX.Opnd.reg 3702, PTX.Opnd.reg 3703] } }) :=
  codeSlice_at shardCode_ok (i := 108) rfl

theorem code_4717 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4717]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5255],
          srcs := [PTX.Opnd.reg 3700, PTX.Opnd.reg 3701] } }) :=
  codeSlice_at shardCode_ok (i := 109) rfl

theorem code_4718 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4718]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5256],
          srcs := [PTX.Opnd.reg 5255, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 110) rfl

theorem code_4719 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4719]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5257],
          srcs := [PTX.Opnd.reg 5254, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 111) rfl

theorem code_4720 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4720]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5258],
          srcs := [PTX.Opnd.reg 5253, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 112) rfl

theorem code_4721 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4721]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5259],
          srcs := [PTX.Opnd.reg 5252, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 113) rfl

theorem code_4722 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4722]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5260],
          srcs := [PTX.Opnd.reg 5251, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 114) rfl

theorem code_4723 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4723]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5261],
          srcs := [PTX.Opnd.reg 5250, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 115) rfl

theorem code_4724 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4724]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5262],
          srcs := [PTX.Opnd.reg 5249, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 116) rfl

theorem code_4725 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4725]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5263],
          srcs := [PTX.Opnd.reg 5248, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 117) rfl

theorem code_4726 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4726]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3716, some 3717], srcs := [PTX.Opnd.reg 5263] } }) :=
  codeSlice_at shardCode_ok (i := 118) rfl

theorem code_4727 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4727]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3718, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3717, PTX.Opnd.reg 3716] } }) :=
  codeSlice_at shardCode_ok (i := 119) rfl

theorem code_4728 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4728]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3719, some 3720], srcs := [PTX.Opnd.reg 5262] } }) :=
  codeSlice_at shardCode_ok (i := 120) rfl

theorem code_4729 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4729]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3721, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3720, PTX.Opnd.reg 3719] } }) :=
  codeSlice_at shardCode_ok (i := 121) rfl

theorem code_4730 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4730]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3722, some 3723], srcs := [PTX.Opnd.reg 5261] } }) :=
  codeSlice_at shardCode_ok (i := 122) rfl

theorem code_4731 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4731]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3724, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3723, PTX.Opnd.reg 3722] } }) :=
  codeSlice_at shardCode_ok (i := 123) rfl

theorem code_4732 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4732]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3725, some 3726], srcs := [PTX.Opnd.reg 5260] } }) :=
  codeSlice_at shardCode_ok (i := 124) rfl

theorem code_4733 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4733]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3727, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3726, PTX.Opnd.reg 3725] } }) :=
  codeSlice_at shardCode_ok (i := 125) rfl

theorem code_4734 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4734]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3728, some 3729], srcs := [PTX.Opnd.reg 5259] } }) :=
  codeSlice_at shardCode_ok (i := 126) rfl

theorem code_4735 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4735]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3730, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3729, PTX.Opnd.reg 3728] } }) :=
  codeSlice_at shardCode_ok (i := 127) rfl

theorem code_4736 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4736]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3731, some 3732], srcs := [PTX.Opnd.reg 5258] } }) :=
  codeSlice_at shardCode_ok (i := 128) rfl

theorem code_4737 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4737]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3733, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3732, PTX.Opnd.reg 3731] } }) :=
  codeSlice_at shardCode_ok (i := 129) rfl

theorem code_4738 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4738]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3734, some 3735], srcs := [PTX.Opnd.reg 5257] } }) :=
  codeSlice_at shardCode_ok (i := 130) rfl

theorem code_4739 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4739]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3736, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3735, PTX.Opnd.reg 3734] } }) :=
  codeSlice_at shardCode_ok (i := 131) rfl

theorem code_4740 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4740]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3737, some 3738], srcs := [PTX.Opnd.reg 5256] } }) :=
  codeSlice_at shardCode_ok (i := 132) rfl

theorem code_4741 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4741]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3739, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3738, PTX.Opnd.reg 3737] } }) :=
  codeSlice_at shardCode_ok (i := 133) rfl

theorem code_4742 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4742]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 657 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 3739, PTX.Opnd.reg 3736, PTX.Opnd.reg 3733, PTX.Opnd.reg 3730],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 9) rfl

theorem code_4743 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4743]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 658 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 3727, PTX.Opnd.reg 3724, PTX.Opnd.reg 3721, PTX.Opnd.reg 3718],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 10) rfl

theorem code_4744 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4744]? = some (
    { guard := none,
      op := PTX.Op.tcLd [3740, 3741, 3742, 3743, 3744, 3745, 3746, 3747, 3748, 3749, 3750, 3751,
          3752, 3753, 3754, 3755] 641 (PTX.TcShape.s32x32b) none }) :=
  codeTable_at siteTable_ok (i := 11) rfl

theorem code_4745 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4745]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5264],
          srcs := [PTX.Opnd.reg 3754, PTX.Opnd.reg 3755] } }) :=
  codeSlice_at shardCode_ok (i := 137) rfl

theorem code_4746 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4746]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5265],
          srcs := [PTX.Opnd.reg 3752, PTX.Opnd.reg 3753] } }) :=
  codeSlice_at shardCode_ok (i := 138) rfl

theorem code_4747 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4747]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5266],
          srcs := [PTX.Opnd.reg 3750, PTX.Opnd.reg 3751] } }) :=
  codeSlice_at shardCode_ok (i := 139) rfl

theorem code_4748 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4748]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5267],
          srcs := [PTX.Opnd.reg 3748, PTX.Opnd.reg 3749] } }) :=
  codeSlice_at shardCode_ok (i := 140) rfl

theorem code_4749 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4749]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5268],
          srcs := [PTX.Opnd.reg 3746, PTX.Opnd.reg 3747] } }) :=
  codeSlice_at shardCode_ok (i := 141) rfl

theorem code_4750 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4750]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5269],
          srcs := [PTX.Opnd.reg 3744, PTX.Opnd.reg 3745] } }) :=
  codeSlice_at shardCode_ok (i := 142) rfl

theorem code_4751 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4751]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5270],
          srcs := [PTX.Opnd.reg 3742, PTX.Opnd.reg 3743] } }) :=
  codeSlice_at shardCode_ok (i := 143) rfl

theorem code_4752 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4752]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5271],
          srcs := [PTX.Opnd.reg 3740, PTX.Opnd.reg 3741] } }) :=
  codeSlice_at shardCode_ok (i := 144) rfl

theorem code_4753 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4753]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5272],
          srcs := [PTX.Opnd.reg 5271, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 145) rfl

theorem code_4754 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4754]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5273],
          srcs := [PTX.Opnd.reg 5270, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 146) rfl

theorem code_4755 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4755]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5274],
          srcs := [PTX.Opnd.reg 5269, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 147) rfl

theorem code_4756 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4756]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5275],
          srcs := [PTX.Opnd.reg 5268, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 148) rfl

theorem code_4757 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4757]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5276],
          srcs := [PTX.Opnd.reg 5267, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 149) rfl

theorem code_4758 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4758]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5277],
          srcs := [PTX.Opnd.reg 5266, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 150) rfl

theorem code_4759 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4759]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5278],
          srcs := [PTX.Opnd.reg 5265, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 151) rfl

theorem code_4760 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4760]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5279],
          srcs := [PTX.Opnd.reg 5264, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 152) rfl

theorem code_4761 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4761]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3756, some 3757], srcs := [PTX.Opnd.reg 5279] } }) :=
  codeSlice_at shardCode_ok (i := 153) rfl

theorem code_4762 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4762]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3758, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3757, PTX.Opnd.reg 3756] } }) :=
  codeSlice_at shardCode_ok (i := 154) rfl

theorem code_4763 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4763]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3759, some 3760], srcs := [PTX.Opnd.reg 5278] } }) :=
  codeSlice_at shardCode_ok (i := 155) rfl

theorem code_4764 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4764]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3761, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3760, PTX.Opnd.reg 3759] } }) :=
  codeSlice_at shardCode_ok (i := 156) rfl

theorem code_4765 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4765]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3762, some 3763], srcs := [PTX.Opnd.reg 5277] } }) :=
  codeSlice_at shardCode_ok (i := 157) rfl

theorem code_4766 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4766]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3764, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3763, PTX.Opnd.reg 3762] } }) :=
  codeSlice_at shardCode_ok (i := 158) rfl

theorem code_4767 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4767]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3765, some 3766], srcs := [PTX.Opnd.reg 5276] } }) :=
  codeSlice_at shardCode_ok (i := 159) rfl

theorem code_4768 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4768]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3767, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3766, PTX.Opnd.reg 3765] } }) :=
  codeSlice_at shardCode_ok (i := 160) rfl

theorem code_4769 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4769]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3768, some 3769], srcs := [PTX.Opnd.reg 5275] } }) :=
  codeSlice_at shardCode_ok (i := 161) rfl

theorem code_4770 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4770]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3770, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3769, PTX.Opnd.reg 3768] } }) :=
  codeSlice_at shardCode_ok (i := 162) rfl

theorem code_4771 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4771]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3771, some 3772], srcs := [PTX.Opnd.reg 5274] } }) :=
  codeSlice_at shardCode_ok (i := 163) rfl

theorem code_4772 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4772]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3773, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3772, PTX.Opnd.reg 3771] } }) :=
  codeSlice_at shardCode_ok (i := 164) rfl

theorem code_4773 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4773]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3774, some 3775], srcs := [PTX.Opnd.reg 5273] } }) :=
  codeSlice_at shardCode_ok (i := 165) rfl

theorem code_4774 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4774]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3776, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3775, PTX.Opnd.reg 3774] } }) :=
  codeSlice_at shardCode_ok (i := 166) rfl

theorem code_4775 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4775]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3777, some 3778], srcs := [PTX.Opnd.reg 5272] } }) :=
  codeSlice_at shardCode_ok (i := 167) rfl

theorem code_4776 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4776]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3779, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3778, PTX.Opnd.reg 3777] } }) :=
  codeSlice_at shardCode_ok (i := 168) rfl

theorem code_4777 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4777]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 626 32, off := 16384 }, dsts := [],
          srcs := [PTX.Opnd.reg 3779, PTX.Opnd.reg 3776, PTX.Opnd.reg 3773, PTX.Opnd.reg 3770],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 12) rfl

theorem code_4778 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4778]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 652 32, off := 16384 }, dsts := [],
          srcs := [PTX.Opnd.reg 3767, PTX.Opnd.reg 3764, PTX.Opnd.reg 3761, PTX.Opnd.reg 3758],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 13) rfl

theorem code_4779 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4779]? = some (
    { guard := none,
      op := PTX.Op.tcLd [3780, 3781, 3782, 3783, 3784, 3785, 3786, 3787, 3788, 3789, 3790, 3791,
          3792, 3793, 3794, 3795] 642 (PTX.TcShape.s32x32b) none }) :=
  codeTable_at siteTable_ok (i := 14) rfl

theorem code_4780 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4780]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5280],
          srcs := [PTX.Opnd.reg 3794, PTX.Opnd.reg 3795] } }) :=
  codeSlice_at shardCode_ok (i := 172) rfl

theorem code_4781 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4781]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5281],
          srcs := [PTX.Opnd.reg 3792, PTX.Opnd.reg 3793] } }) :=
  codeSlice_at shardCode_ok (i := 173) rfl

theorem code_4782 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4782]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5282],
          srcs := [PTX.Opnd.reg 3790, PTX.Opnd.reg 3791] } }) :=
  codeSlice_at shardCode_ok (i := 174) rfl

theorem code_4783 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4783]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5283],
          srcs := [PTX.Opnd.reg 3788, PTX.Opnd.reg 3789] } }) :=
  codeSlice_at shardCode_ok (i := 175) rfl

theorem code_4784 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4784]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5284],
          srcs := [PTX.Opnd.reg 3786, PTX.Opnd.reg 3787] } }) :=
  codeSlice_at shardCode_ok (i := 176) rfl

theorem code_4785 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4785]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5285],
          srcs := [PTX.Opnd.reg 3784, PTX.Opnd.reg 3785] } }) :=
  codeSlice_at shardCode_ok (i := 177) rfl

theorem code_4786 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4786]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5286],
          srcs := [PTX.Opnd.reg 3782, PTX.Opnd.reg 3783] } }) :=
  codeSlice_at shardCode_ok (i := 178) rfl

theorem code_4787 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4787]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5287],
          srcs := [PTX.Opnd.reg 3780, PTX.Opnd.reg 3781] } }) :=
  codeSlice_at shardCode_ok (i := 179) rfl

theorem code_4788 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4788]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5288],
          srcs := [PTX.Opnd.reg 5287, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 180) rfl

theorem code_4789 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4789]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5289],
          srcs := [PTX.Opnd.reg 5286, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 181) rfl

theorem code_4790 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4790]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5290],
          srcs := [PTX.Opnd.reg 5285, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 182) rfl

theorem code_4791 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4791]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5291],
          srcs := [PTX.Opnd.reg 5284, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 183) rfl

theorem code_4792 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4792]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5292],
          srcs := [PTX.Opnd.reg 5283, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 184) rfl

theorem code_4793 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4793]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5293],
          srcs := [PTX.Opnd.reg 5282, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 185) rfl

theorem code_4794 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4794]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5294],
          srcs := [PTX.Opnd.reg 5281, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 186) rfl

theorem code_4795 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4795]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5295],
          srcs := [PTX.Opnd.reg 5280, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 187) rfl

theorem code_4796 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4796]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3796, some 3797], srcs := [PTX.Opnd.reg 5295] } }) :=
  codeSlice_at shardCode_ok (i := 188) rfl

theorem code_4797 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4797]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3798, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3797, PTX.Opnd.reg 3796] } }) :=
  codeSlice_at shardCode_ok (i := 189) rfl

theorem code_4798 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4798]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3799, some 3800], srcs := [PTX.Opnd.reg 5294] } }) :=
  codeSlice_at shardCode_ok (i := 190) rfl

theorem code_4799 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4799]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3801, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3800, PTX.Opnd.reg 3799] } }) :=
  codeSlice_at shardCode_ok (i := 191) rfl

theorem code_4800 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4800]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3802, some 3803], srcs := [PTX.Opnd.reg 5293] } }) :=
  codeSlice_at shardCode_ok (i := 192) rfl

theorem code_4801 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4801]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3804, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3803, PTX.Opnd.reg 3802] } }) :=
  codeSlice_at shardCode_ok (i := 193) rfl

theorem code_4802 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4802]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3805, some 3806], srcs := [PTX.Opnd.reg 5292] } }) :=
  codeSlice_at shardCode_ok (i := 194) rfl

theorem code_4803 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4803]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3807, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3806, PTX.Opnd.reg 3805] } }) :=
  codeSlice_at shardCode_ok (i := 195) rfl

theorem code_4804 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4804]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3808, some 3809], srcs := [PTX.Opnd.reg 5291] } }) :=
  codeSlice_at shardCode_ok (i := 196) rfl

theorem code_4805 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4805]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3810, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3809, PTX.Opnd.reg 3808] } }) :=
  codeSlice_at shardCode_ok (i := 197) rfl

theorem code_4806 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4806]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3811, some 3812], srcs := [PTX.Opnd.reg 5290] } }) :=
  codeSlice_at shardCode_ok (i := 198) rfl

theorem code_4807 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4807]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3813, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3812, PTX.Opnd.reg 3811] } }) :=
  codeSlice_at shardCode_ok (i := 199) rfl

theorem code_4808 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4808]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3814, some 3815], srcs := [PTX.Opnd.reg 5289] } }) :=
  codeSlice_at shardCode_ok (i := 200) rfl

theorem code_4809 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4809]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3816, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3815, PTX.Opnd.reg 3814] } }) :=
  codeSlice_at shardCode_ok (i := 201) rfl

theorem code_4810 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4810]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3817, some 3818], srcs := [PTX.Opnd.reg 5288] } }) :=
  codeSlice_at shardCode_ok (i := 202) rfl

theorem code_4811 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4811]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3819, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3818, PTX.Opnd.reg 3817] } }) :=
  codeSlice_at shardCode_ok (i := 203) rfl

theorem code_4812 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4812]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 653 32, off := 16384 }, dsts := [],
          srcs := [PTX.Opnd.reg 3819, PTX.Opnd.reg 3816, PTX.Opnd.reg 3813, PTX.Opnd.reg 3810],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 15) rfl

theorem code_4813 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4813]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 654 32, off := 16384 }, dsts := [],
          srcs := [PTX.Opnd.reg 3807, PTX.Opnd.reg 3804, PTX.Opnd.reg 3801, PTX.Opnd.reg 3798],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 16) rfl

theorem code_4814 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4814]? = some (
    { guard := none,
      op := PTX.Op.tcLd [3820, 3821, 3822, 3823, 3824, 3825, 3826, 3827, 3828, 3829, 3830, 3831,
          3832, 3833, 3834, 3835] 643 (PTX.TcShape.s32x32b) none }) :=
  codeTable_at siteTable_ok (i := 17) rfl

theorem code_4815 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4815]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5296],
          srcs := [PTX.Opnd.reg 3834, PTX.Opnd.reg 3835] } }) :=
  codeSlice_at shardCode_ok (i := 207) rfl

theorem code_4816 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4816]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5297],
          srcs := [PTX.Opnd.reg 3832, PTX.Opnd.reg 3833] } }) :=
  codeSlice_at shardCode_ok (i := 208) rfl

theorem code_4817 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4817]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5298],
          srcs := [PTX.Opnd.reg 3830, PTX.Opnd.reg 3831] } }) :=
  codeSlice_at shardCode_ok (i := 209) rfl

theorem code_4818 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4818]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5299],
          srcs := [PTX.Opnd.reg 3828, PTX.Opnd.reg 3829] } }) :=
  codeSlice_at shardCode_ok (i := 210) rfl

theorem code_4819 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4819]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5300],
          srcs := [PTX.Opnd.reg 3826, PTX.Opnd.reg 3827] } }) :=
  codeSlice_at shardCode_ok (i := 211) rfl

theorem code_4820 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4820]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5301],
          srcs := [PTX.Opnd.reg 3824, PTX.Opnd.reg 3825] } }) :=
  codeSlice_at shardCode_ok (i := 212) rfl

theorem code_4821 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4821]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5302],
          srcs := [PTX.Opnd.reg 3822, PTX.Opnd.reg 3823] } }) :=
  codeSlice_at shardCode_ok (i := 213) rfl

theorem code_4822 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4822]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5303],
          srcs := [PTX.Opnd.reg 3820, PTX.Opnd.reg 3821] } }) :=
  codeSlice_at shardCode_ok (i := 214) rfl

theorem code_4823 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4823]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5304],
          srcs := [PTX.Opnd.reg 5303, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 215) rfl

theorem code_4824 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4824]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5305],
          srcs := [PTX.Opnd.reg 5302, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 216) rfl

theorem code_4825 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4825]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5306],
          srcs := [PTX.Opnd.reg 5301, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 217) rfl

theorem code_4826 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4826]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5307],
          srcs := [PTX.Opnd.reg 5300, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 218) rfl

theorem code_4827 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4827]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5308],
          srcs := [PTX.Opnd.reg 5299, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 219) rfl

theorem code_4828 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4828]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5309],
          srcs := [PTX.Opnd.reg 5298, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 220) rfl

theorem code_4829 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4829]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5310],
          srcs := [PTX.Opnd.reg 5297, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 221) rfl

theorem code_4830 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4830]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5311],
          srcs := [PTX.Opnd.reg 5296, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 222) rfl

theorem code_4831 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4831]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3836, some 3837], srcs := [PTX.Opnd.reg 5311] } }) :=
  codeSlice_at shardCode_ok (i := 223) rfl

theorem code_4832 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4832]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3838, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3837, PTX.Opnd.reg 3836] } }) :=
  codeSlice_at shardCode_ok (i := 224) rfl

theorem code_4833 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4833]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3839, some 3840], srcs := [PTX.Opnd.reg 5310] } }) :=
  codeSlice_at shardCode_ok (i := 225) rfl

theorem code_4834 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4834]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3841, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3840, PTX.Opnd.reg 3839] } }) :=
  codeSlice_at shardCode_ok (i := 226) rfl

theorem code_4835 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4835]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3842, some 3843], srcs := [PTX.Opnd.reg 5309] } }) :=
  codeSlice_at shardCode_ok (i := 227) rfl

theorem code_4836 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4836]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3844, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3843, PTX.Opnd.reg 3842] } }) :=
  codeSlice_at shardCode_ok (i := 228) rfl

theorem code_4837 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4837]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3845, some 3846], srcs := [PTX.Opnd.reg 5308] } }) :=
  codeSlice_at shardCode_ok (i := 229) rfl

theorem code_4838 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4838]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3847, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3846, PTX.Opnd.reg 3845] } }) :=
  codeSlice_at shardCode_ok (i := 230) rfl

theorem code_4839 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4839]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3848, some 3849], srcs := [PTX.Opnd.reg 5307] } }) :=
  codeSlice_at shardCode_ok (i := 231) rfl

theorem code_4840 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4840]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3850, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3849, PTX.Opnd.reg 3848] } }) :=
  codeSlice_at shardCode_ok (i := 232) rfl

theorem code_4841 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4841]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3851, some 3852], srcs := [PTX.Opnd.reg 5306] } }) :=
  codeSlice_at shardCode_ok (i := 233) rfl

theorem code_4842 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4842]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3853, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3852, PTX.Opnd.reg 3851] } }) :=
  codeSlice_at shardCode_ok (i := 234) rfl

theorem code_4843 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4843]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3854, some 3855], srcs := [PTX.Opnd.reg 5305] } }) :=
  codeSlice_at shardCode_ok (i := 235) rfl

theorem code_4844 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4844]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3856, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3855, PTX.Opnd.reg 3854] } }) :=
  codeSlice_at shardCode_ok (i := 236) rfl

theorem code_4845 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4845]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3857, some 3858], srcs := [PTX.Opnd.reg 5304] } }) :=
  codeSlice_at shardCode_ok (i := 237) rfl

theorem code_4846 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4846]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3859, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3858, PTX.Opnd.reg 3857] } }) :=
  codeSlice_at shardCode_ok (i := 238) rfl

theorem code_4847 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4847]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 655 32, off := 16384 }, dsts := [],
          srcs := [PTX.Opnd.reg 3859, PTX.Opnd.reg 3856, PTX.Opnd.reg 3853, PTX.Opnd.reg 3850],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 18) rfl

theorem code_4848 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4848]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 656 32, off := 16384 }, dsts := [],
          srcs := [PTX.Opnd.reg 3847, PTX.Opnd.reg 3844, PTX.Opnd.reg 3841, PTX.Opnd.reg 3838],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 19) rfl

theorem code_4849 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4849]? = some (
    { guard := none,
      op := PTX.Op.tcLd [3860, 3861, 3862, 3863, 3864, 3865, 3866, 3867, 3868, 3869, 3870, 3871,
          3872, 3873, 3874, 3875] 644 (PTX.TcShape.s32x32b) none }) :=
  codeTable_at siteTable_ok (i := 20) rfl

theorem code_4850 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4850]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5312],
          srcs := [PTX.Opnd.reg 3874, PTX.Opnd.reg 3875] } }) :=
  codeSlice_at shardCode_ok (i := 242) rfl

theorem code_4851 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4851]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5313],
          srcs := [PTX.Opnd.reg 3872, PTX.Opnd.reg 3873] } }) :=
  codeSlice_at shardCode_ok (i := 243) rfl

theorem code_4852 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4852]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5314],
          srcs := [PTX.Opnd.reg 3870, PTX.Opnd.reg 3871] } }) :=
  codeSlice_at shardCode_ok (i := 244) rfl

theorem code_4853 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4853]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5315],
          srcs := [PTX.Opnd.reg 3868, PTX.Opnd.reg 3869] } }) :=
  codeSlice_at shardCode_ok (i := 245) rfl

theorem code_4854 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4854]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5316],
          srcs := [PTX.Opnd.reg 3866, PTX.Opnd.reg 3867] } }) :=
  codeSlice_at shardCode_ok (i := 246) rfl

theorem code_4855 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4855]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5317],
          srcs := [PTX.Opnd.reg 3864, PTX.Opnd.reg 3865] } }) :=
  codeSlice_at shardCode_ok (i := 247) rfl

theorem code_4856 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4856]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5318],
          srcs := [PTX.Opnd.reg 3862, PTX.Opnd.reg 3863] } }) :=
  codeSlice_at shardCode_ok (i := 248) rfl

theorem code_4857 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4857]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 5319],
          srcs := [PTX.Opnd.reg 3860, PTX.Opnd.reg 3861] } }) :=
  codeSlice_at shardCode_ok (i := 249) rfl

theorem code_4858 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4858]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5320],
          srcs := [PTX.Opnd.reg 5319, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 250) rfl

theorem code_4859 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4859]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5321],
          srcs := [PTX.Opnd.reg 5318, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 251) rfl

theorem code_4860 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4860]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5322],
          srcs := [PTX.Opnd.reg 5317, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 252) rfl

theorem code_4861 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4861]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5323],
          srcs := [PTX.Opnd.reg 5316, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 253) rfl

theorem code_4862 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4862]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5324],
          srcs := [PTX.Opnd.reg 5315, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 254) rfl

theorem code_4863 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4863]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5325],
          srcs := [PTX.Opnd.reg 5314, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 255) rfl

theorem code_4864 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4864]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5326],
          srcs := [PTX.Opnd.reg 5313, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 256) rfl

theorem code_4865 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4865]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 5327],
          srcs := [PTX.Opnd.reg 5312, PTX.Opnd.reg 5199] } }) :=
  codeSlice_at shardCode_ok (i := 257) rfl

theorem code_4866 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4866]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3876, some 3877], srcs := [PTX.Opnd.reg 5327] } }) :=
  codeSlice_at shardCode_ok (i := 258) rfl

theorem code_4867 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4867]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3878, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3877, PTX.Opnd.reg 3876] } }) :=
  codeSlice_at shardCode_ok (i := 259) rfl

theorem code_4868 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4868]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3879, some 3880], srcs := [PTX.Opnd.reg 5326] } }) :=
  codeSlice_at shardCode_ok (i := 260) rfl

theorem code_4869 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4869]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3881, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3880, PTX.Opnd.reg 3879] } }) :=
  codeSlice_at shardCode_ok (i := 261) rfl

theorem code_4870 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4870]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3882, some 3883], srcs := [PTX.Opnd.reg 5325] } }) :=
  codeSlice_at shardCode_ok (i := 262) rfl

theorem code_4871 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4871]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3884, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3883, PTX.Opnd.reg 3882] } }) :=
  codeSlice_at shardCode_ok (i := 263) rfl

theorem code_4872 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4872]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3885, some 3886], srcs := [PTX.Opnd.reg 5324] } }) :=
  codeSlice_at shardCode_ok (i := 264) rfl

theorem code_4873 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4873]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3887, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3886, PTX.Opnd.reg 3885] } }) :=
  codeSlice_at shardCode_ok (i := 265) rfl

theorem code_4874 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4874]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3888, some 3889], srcs := [PTX.Opnd.reg 5323] } }) :=
  codeSlice_at shardCode_ok (i := 266) rfl

theorem code_4875 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4875]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3890, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3889, PTX.Opnd.reg 3888] } }) :=
  codeSlice_at shardCode_ok (i := 267) rfl

theorem code_4876 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4876]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3891, some 3892], srcs := [PTX.Opnd.reg 5322] } }) :=
  codeSlice_at shardCode_ok (i := 268) rfl

theorem code_4877 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4877]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3893, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3892, PTX.Opnd.reg 3891] } }) :=
  codeSlice_at shardCode_ok (i := 269) rfl

theorem code_4878 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4878]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3894, some 3895], srcs := [PTX.Opnd.reg 5321] } }) :=
  codeSlice_at shardCode_ok (i := 270) rfl

theorem code_4879 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4879]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3896, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3895, PTX.Opnd.reg 3894] } }) :=
  codeSlice_at shardCode_ok (i := 271) rfl

theorem code_4880 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4880]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3897, some 3898], srcs := [PTX.Opnd.reg 5320] } }) :=
  codeSlice_at shardCode_ok (i := 272) rfl

theorem code_4881 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4881]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3899, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 3898, PTX.Opnd.reg 3897] } }) :=
  codeSlice_at shardCode_ok (i := 273) rfl

theorem code_4882 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4882]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 657 32, off := 16384 }, dsts := [],
          srcs := [PTX.Opnd.reg 3899, PTX.Opnd.reg 3896, PTX.Opnd.reg 3893, PTX.Opnd.reg 3890],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 21) rfl

theorem code_4883 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4883]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 658 32, off := 16384 }, dsts := [],
          srcs := [PTX.Opnd.reg 3887, PTX.Opnd.reg 3884, PTX.Opnd.reg 3881, PTX.Opnd.reg 3878],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 22) rfl

theorem code_4884 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4884]? = some (
    { guard := none,
      op := PTX.Op.fence (PTX.FenceInstr.proxy
          (PTX.ProxyFence.async (some (PTX.StateSpace.shared (PTX.SharedWindow.cta)))) none
          none) }) :=
  codeTable_at siteTable_ok (i := 23) rfl

theorem code_4885 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4885]? = some (
    { guard := none,
      op := PTX.Op.mbarArrive 621 0 (PTX.Opnd.imm 0) (PTX.Opnd.reg 3253) true true
        (PTX.MbarScope.cta) none }) :=
  codeTable_at siteTable_ok (i := 24) rfl

theorem code_4886 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4886]? = some (
    { guard := none,
      op := PTX.Op.mbarArrive 661 0 (PTX.Opnd.imm 0) (PTX.Opnd.reg 3253) false true
        (PTX.MbarScope.cta) (some 5328) }) :=
  codeTable_at siteTable_ok (i := 25) rfl

theorem code_4887 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4887]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3937], srcs := [PTX.Opnd.reg 3937, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 279) rfl

theorem code_4888 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4888]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3939], srcs := [PTX.Opnd.reg 3939, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 280) rfl

theorem code_4889 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4889]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3936], srcs := [PTX.Opnd.reg 3936, PTX.Opnd.reg 660] } }) :=
  codeSlice_at shardCode_ok (i := 281) rfl

theorem code_4890 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4890]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 306],
          srcs := [PTX.Opnd.reg 3936, PTX.Opnd.reg 3907] } }) :=
  codeSlice_at shardCode_ok (i := 282) rfl

theorem code_4891 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4891]? = some (
    { guard := some (306, false), op := PTX.Op.bra 3845 false }) :=
  codeSlice_at shardCode_ok (i := 283) rfl

theorem code_4892 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4892]? = some (
    { guard := none,
      op := PTX.Op.mbarWait 5672 3900 0 (PTX.Opnd.reg 3939) true (PTX.MbarScope.cta) }) :=
  codeTable_at siteTable_ok (i := 26) rfl

theorem code_4893 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4893]? = some (
    { guard := some (5672, false), op := PTX.Op.bra 4895 true }) :=
  codeSlice_at shardCode_ok (i := 285) rfl

theorem code_4894 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4894]? = some (
    { guard := none, op := PTX.Op.bra 4892 true }) :=
  codeSlice_at shardCode_ok (i := 286) rfl

theorem code_4895 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4895]? = some (
    { guard := none, op := PTX.Op.barArrive (PTX.Opnd.imm 2) (PTX.Opnd.imm 416) true }) :=
  codeTable_at siteTable_ok (i := 27) rfl

theorem code_4896 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[4896]? = some (
    { guard := none, op := PTX.Op.ret }) :=
  codeTable_at siteTable_ok (i := 28) rfl

abbrev code_fenceProxy_1 := code_4884
abbrev code_mbarArrive_26 := code_4885
abbrev code_mbarArrive_27 := code_4886
abbrev code_mbarWait_40 := code_4892
abbrev code_barArrive_4 := code_4895
abbrev code_exit_0 := code_4896

end PTX.Kernels.FlashAttn4Fwd.Flow

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Cert.Shard11

@[expose] public section

set_option linter.style.longLine false

namespace PTX.Kernels.TmlFa4Fwd.Flow
open PTX PTX.V5.Cert PTX.Kernels.TmlFa4Fwd.Proof.Shard11

theorem code_5632 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5632]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4511, some 4512], srcs := [PTX.Opnd.reg 8413] } } :=
  codeSlice_at shardCode_ok (i := 0) rfl

theorem code_5633 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5633]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4513],
          srcs := [PTX.Opnd.reg 4501, PTX.Opnd.reg 4511, PTX.Opnd.reg 4512] } } :=
  codeSlice_at shardCode_ok (i := 1) rfl

theorem code_5634 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5634]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4514, some 4515], srcs := [PTX.Opnd.reg 8415] } } :=
  codeSlice_at shardCode_ok (i := 2) rfl

theorem code_5635 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5635]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4516],
          srcs := [PTX.Opnd.reg 4504, PTX.Opnd.reg 4514, PTX.Opnd.reg 4515] } } :=
  codeSlice_at shardCode_ok (i := 3) rfl

theorem code_5636 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5636]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4517, some 4518], srcs := [PTX.Opnd.reg 8417] } } :=
  codeSlice_at shardCode_ok (i := 4) rfl

theorem code_5637 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5637]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4519],
          srcs := [PTX.Opnd.reg 4507, PTX.Opnd.reg 4517, PTX.Opnd.reg 4518] } } :=
  codeSlice_at shardCode_ok (i := 5) rfl

theorem code_5638 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5638]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4520, some 4521], srcs := [PTX.Opnd.reg 8419] } } :=
  codeSlice_at shardCode_ok (i := 6) rfl

theorem code_5639 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5639]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4522],
          srcs := [PTX.Opnd.reg 4510, PTX.Opnd.reg 4520, PTX.Opnd.reg 4521] } } :=
  codeSlice_at shardCode_ok (i := 7) rfl

theorem code_5640 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5640]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4523, some 4524], srcs := [PTX.Opnd.reg 8421] } } :=
  codeSlice_at shardCode_ok (i := 8) rfl

theorem code_5641 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5641]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4525],
          srcs := [PTX.Opnd.reg 4513, PTX.Opnd.reg 4523, PTX.Opnd.reg 4524] } } :=
  codeSlice_at shardCode_ok (i := 9) rfl

theorem code_5642 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5642]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4526, some 4527], srcs := [PTX.Opnd.reg 8423] } } :=
  codeSlice_at shardCode_ok (i := 10) rfl

theorem code_5643 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5643]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4528],
          srcs := [PTX.Opnd.reg 4516, PTX.Opnd.reg 4526, PTX.Opnd.reg 4527] } } :=
  codeSlice_at shardCode_ok (i := 11) rfl

theorem code_5644 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5644]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4529, some 4530], srcs := [PTX.Opnd.reg 8425] } } :=
  codeSlice_at shardCode_ok (i := 12) rfl

theorem code_5645 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5645]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4531],
          srcs := [PTX.Opnd.reg 4519, PTX.Opnd.reg 4529, PTX.Opnd.reg 4530] } } :=
  codeSlice_at shardCode_ok (i := 13) rfl

theorem code_5646 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5646]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4532, some 4533], srcs := [PTX.Opnd.reg 8427] } } :=
  codeSlice_at shardCode_ok (i := 14) rfl

theorem code_5647 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5647]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4534],
          srcs := [PTX.Opnd.reg 4522, PTX.Opnd.reg 4532, PTX.Opnd.reg 4533] } } :=
  codeSlice_at shardCode_ok (i := 15) rfl

theorem code_5648 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5648]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4535, some 4536], srcs := [PTX.Opnd.reg 8429] } } :=
  codeSlice_at shardCode_ok (i := 16) rfl

theorem code_5649 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5649]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4537],
          srcs := [PTX.Opnd.reg 4525, PTX.Opnd.reg 4535, PTX.Opnd.reg 4536] } } :=
  codeSlice_at shardCode_ok (i := 17) rfl

theorem code_5650 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5650]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4538, some 4539], srcs := [PTX.Opnd.reg 8431] } } :=
  codeSlice_at shardCode_ok (i := 18) rfl

theorem code_5651 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5651]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4540],
          srcs := [PTX.Opnd.reg 4528, PTX.Opnd.reg 4538, PTX.Opnd.reg 4539] } } :=
  codeSlice_at shardCode_ok (i := 19) rfl

theorem code_5652 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5652]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4541, some 4542], srcs := [PTX.Opnd.reg 8433] } } :=
  codeSlice_at shardCode_ok (i := 20) rfl

theorem code_5653 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5653]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4543],
          srcs := [PTX.Opnd.reg 4531, PTX.Opnd.reg 4541, PTX.Opnd.reg 4542] } } :=
  codeSlice_at shardCode_ok (i := 21) rfl

theorem code_5654 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5654]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4544, some 4545], srcs := [PTX.Opnd.reg 8435] } } :=
  codeSlice_at shardCode_ok (i := 22) rfl

theorem code_5655 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5655]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4546],
          srcs := [PTX.Opnd.reg 4534, PTX.Opnd.reg 4544, PTX.Opnd.reg 4545] } } :=
  codeSlice_at shardCode_ok (i := 23) rfl

theorem code_5656 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5656]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4547, some 4548], srcs := [PTX.Opnd.reg 8437] } } :=
  codeSlice_at shardCode_ok (i := 24) rfl

theorem code_5657 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5657]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4549],
          srcs := [PTX.Opnd.reg 4537, PTX.Opnd.reg 4547, PTX.Opnd.reg 4548] } } :=
  codeSlice_at shardCode_ok (i := 25) rfl

theorem code_5658 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5658]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4550, some 4551], srcs := [PTX.Opnd.reg 8439] } } :=
  codeSlice_at shardCode_ok (i := 26) rfl

theorem code_5659 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5659]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4552],
          srcs := [PTX.Opnd.reg 4540, PTX.Opnd.reg 4550, PTX.Opnd.reg 4551] } } :=
  codeSlice_at shardCode_ok (i := 27) rfl

theorem code_5660 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5660]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4553, some 4554], srcs := [PTX.Opnd.reg 8441] } } :=
  codeSlice_at shardCode_ok (i := 28) rfl

theorem code_5661 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5661]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4555],
          srcs := [PTX.Opnd.reg 4543, PTX.Opnd.reg 4553, PTX.Opnd.reg 4554] } } :=
  codeSlice_at shardCode_ok (i := 29) rfl

theorem code_5662 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5662]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4556, some 4557], srcs := [PTX.Opnd.reg 8443] } } :=
  codeSlice_at shardCode_ok (i := 30) rfl

theorem code_5663 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5663]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4558],
          srcs := [PTX.Opnd.reg 4546, PTX.Opnd.reg 4556, PTX.Opnd.reg 4557] } } :=
  codeSlice_at shardCode_ok (i := 31) rfl

theorem code_5664 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5664]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4559], srcs := [PTX.Opnd.reg 4549, PTX.Opnd.reg 4552] } } :=
  codeSlice_at shardCode_ok (i := 32) rfl

theorem code_5665 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5665]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4560],
          srcs := [PTX.Opnd.reg 4559, PTX.Opnd.reg 4555, PTX.Opnd.reg 4558] } } :=
  codeSlice_at shardCode_ok (i := 33) rfl

theorem code_5666 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5666]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.setp (PTX.FCmp.unord (PTX.Cmp.ne)) none,
          ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [], cmpTy := none, rnd := none,
          mode := PTX.FMode.ieee, ftz := false, sat := false, relu := false, oob := false,
          nanMod := false, xorsign := false, absMod := false, dsts := [some 635],
          srcs := [PTX.Opnd.reg 4560, PTX.Opnd.f32imm 4286578688] } } :=
  codeSlice_at shardCode_ok (i := 34) rfl

theorem code_5667 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5667]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 4561],
          srcs := [PTX.Opnd.reg 4560, PTX.Opnd.f32imm 0, PTX.Opnd.reg 635] } } :=
  codeSlice_at shardCode_ok (i := 35) rfl

theorem code_5668 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5668]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4562], srcs := [PTX.Opnd.reg 7251, PTX.Opnd.reg 4561] } } :=
  codeSlice_at shardCode_ok (i := 36) rfl

theorem code_5669 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5669]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4563], srcs := [PTX.Opnd.reg 7132, PTX.Opnd.reg 4562] } } :=
  codeSlice_at shardCode_ok (i := 37) rfl

theorem code_5670 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5670]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4564], srcs := [PTX.Opnd.reg 4563] } } :=
  codeSlice_at shardCode_ok (i := 38) rfl

theorem code_5671 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5671]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.setp (PTX.FCmp.ord (PTX.Cmp.ge)) none,
          ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [], cmpTy := none, rnd := none,
          mode := PTX.FMode.ieee, ftz := false, sat := false, relu := false, oob := false,
          nanMod := false, xorsign := false, absMod := false, dsts := [some 636],
          srcs := [PTX.Opnd.reg 4563, PTX.Opnd.f32imm 3238002688] } } :=
  codeSlice_at shardCode_ok (i := 39) rfl

theorem code_5672 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5672]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 7256],
          srcs := [PTX.Opnd.reg 7251, PTX.Opnd.reg 4560, PTX.Opnd.reg 636] } } :=
  codeSlice_at shardCode_ok (i := 40) rfl

theorem code_5673 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5673]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 4565],
          srcs := [PTX.Opnd.reg 7251, PTX.Opnd.reg 4561, PTX.Opnd.reg 636] } } :=
  codeSlice_at shardCode_ok (i := 41) rfl

theorem code_5674 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5674]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 1362],
          srcs := [PTX.Opnd.f32imm 1065353216, PTX.Opnd.reg 4564, PTX.Opnd.reg 636] } } :=
  codeSlice_at shardCode_ok (i := 42) rfl

theorem code_5675 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5675]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 637], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 43) rfl

theorem code_5676 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5676]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4566],
          srcs := [PTX.Opnd.imm 128, PTX.Opnd.imm 0, PTX.Opnd.reg 637] } } :=
  codeSlice_at shardCode_ok (i := 44) rfl

theorem code_5677 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5677]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 4567],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.tid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 45) rfl

theorem code_5678 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5678]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4568], srcs := [PTX.Opnd.reg 4567, PTX.Opnd.imm 127] } } :=
  codeSlice_at shardCode_ok (i := 46) rfl

theorem code_5679 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5679]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4569], srcs := [PTX.Opnd.reg 4566, PTX.Opnd.reg 4568] } } :=
  codeSlice_at shardCode_ok (i := 47) rfl

theorem code_5680 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5680]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4570], srcs := [PTX.Opnd.reg 4569, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 48) rfl

theorem code_5681 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5681]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 4571], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 4570] } } :=
  codeSlice_at shardCode_ok (i := 49) rfl

theorem code_5682 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5682]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4571 32, off := 368 }, dsts := [],
          srcs := [PTX.Opnd.reg 1362], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 50) rfl

theorem code_5683 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5683]? = some
    { guard := none, op := PTX.Op.barArrive (PTX.Opnd.reg 5127) (PTX.Opnd.imm 64) true } :=
  codeSlice_at shardCode_ok (i := 51) rfl

theorem code_5684 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5684]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4572], srcs := [PTX.Opnd.reg 4565, PTX.Opnd.reg 1230] } } :=
  codeSlice_at shardCode_ok (i := 52) rfl

theorem code_5685 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5685]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8444],
          srcs := [PTX.Opnd.reg 4572, PTX.Opnd.reg 4572] } } :=
  codeSlice_at shardCode_ok (i := 53) rfl

theorem code_5686 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5686]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8445],
          srcs := [PTX.Opnd.reg 7132, PTX.Opnd.reg 7132] } } :=
  codeSlice_at shardCode_ok (i := 54) rfl

theorem code_5687 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5687]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8446],
          srcs := [PTX.Opnd.reg 8317, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 55) rfl

theorem code_5688 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5688]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1363, some 1364], srcs := [PTX.Opnd.reg 8446] } } :=
  codeSlice_at shardCode_ok (i := 56) rfl

theorem code_5689 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5689]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8447],
          srcs := [PTX.Opnd.reg 8319, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 57) rfl

theorem code_5690 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5690]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1365, some 1366], srcs := [PTX.Opnd.reg 8447] } } :=
  codeSlice_at shardCode_ok (i := 58) rfl

theorem code_5691 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5691]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8448],
          srcs := [PTX.Opnd.reg 8321, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 59) rfl

theorem code_5692 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5692]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1367, some 1368], srcs := [PTX.Opnd.reg 8448] } } :=
  codeSlice_at shardCode_ok (i := 60) rfl

theorem code_5693 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5693]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8449],
          srcs := [PTX.Opnd.reg 8323, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 61) rfl

theorem code_5694 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5694]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1369, some 1370], srcs := [PTX.Opnd.reg 8449] } } :=
  codeSlice_at shardCode_ok (i := 62) rfl

theorem code_5695 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5695]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8450],
          srcs := [PTX.Opnd.reg 8325, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 63) rfl

theorem code_5696 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5696]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1371, some 1372], srcs := [PTX.Opnd.reg 8450] } } :=
  codeSlice_at shardCode_ok (i := 64) rfl

theorem code_5697 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5697]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8451],
          srcs := [PTX.Opnd.reg 8327, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 65) rfl

theorem code_5698 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5698]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1373, some 1374], srcs := [PTX.Opnd.reg 8451] } } :=
  codeSlice_at shardCode_ok (i := 66) rfl

theorem code_5699 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5699]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8452],
          srcs := [PTX.Opnd.reg 8329, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 67) rfl

theorem code_5700 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5700]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1375, some 1376], srcs := [PTX.Opnd.reg 8452] } } :=
  codeSlice_at shardCode_ok (i := 68) rfl

theorem code_5701 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5701]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8453],
          srcs := [PTX.Opnd.reg 8331, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 69) rfl

theorem code_5702 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5702]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1377, some 1378], srcs := [PTX.Opnd.reg 8453] } } :=
  codeSlice_at shardCode_ok (i := 70) rfl

theorem code_5703 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5703]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8454],
          srcs := [PTX.Opnd.reg 8333, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 71) rfl

theorem code_5704 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5704]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1379, some 1380], srcs := [PTX.Opnd.reg 8454] } } :=
  codeSlice_at shardCode_ok (i := 72) rfl

theorem code_5705 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5705]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8455],
          srcs := [PTX.Opnd.reg 8335, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 73) rfl

theorem code_5706 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5706]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1381, some 1382], srcs := [PTX.Opnd.reg 8455] } } :=
  codeSlice_at shardCode_ok (i := 74) rfl

theorem code_5707 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5707]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8456],
          srcs := [PTX.Opnd.reg 8337, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 75) rfl

theorem code_5708 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5708]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1383, some 1384], srcs := [PTX.Opnd.reg 8456] } } :=
  codeSlice_at shardCode_ok (i := 76) rfl

theorem code_5709 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5709]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8457],
          srcs := [PTX.Opnd.reg 8339, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 77) rfl

theorem code_5710 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5710]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1385, some 1386], srcs := [PTX.Opnd.reg 8457] } } :=
  codeSlice_at shardCode_ok (i := 78) rfl

theorem code_5711 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5711]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8458],
          srcs := [PTX.Opnd.reg 8341, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 79) rfl

theorem code_5712 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5712]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1387, some 1388], srcs := [PTX.Opnd.reg 8458] } } :=
  codeSlice_at shardCode_ok (i := 80) rfl

theorem code_5713 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5713]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8459],
          srcs := [PTX.Opnd.reg 8343, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 81) rfl

theorem code_5714 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5714]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1389, some 1390], srcs := [PTX.Opnd.reg 8459] } } :=
  codeSlice_at shardCode_ok (i := 82) rfl

theorem code_5715 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5715]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8460],
          srcs := [PTX.Opnd.reg 8345, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 83) rfl

theorem code_5716 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5716]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1391, some 1392], srcs := [PTX.Opnd.reg 8460] } } :=
  codeSlice_at shardCode_ok (i := 84) rfl

theorem code_5717 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5717]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8461],
          srcs := [PTX.Opnd.reg 8347, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 85) rfl

theorem code_5718 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5718]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1393, some 1394], srcs := [PTX.Opnd.reg 8461] } } :=
  codeSlice_at shardCode_ok (i := 86) rfl

theorem code_5719 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5719]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8462],
          srcs := [PTX.Opnd.reg 8349, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 87) rfl

theorem code_5720 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5720]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1395, some 1396], srcs := [PTX.Opnd.reg 8462] } } :=
  codeSlice_at shardCode_ok (i := 88) rfl

theorem code_5721 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5721]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8463],
          srcs := [PTX.Opnd.reg 8351, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 89) rfl

theorem code_5722 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5722]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1397, some 1398], srcs := [PTX.Opnd.reg 8463] } } :=
  codeSlice_at shardCode_ok (i := 90) rfl

theorem code_5723 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5723]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8464],
          srcs := [PTX.Opnd.reg 8353, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 91) rfl

theorem code_5724 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5724]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1399, some 1400], srcs := [PTX.Opnd.reg 8464] } } :=
  codeSlice_at shardCode_ok (i := 92) rfl

theorem code_5725 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5725]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8465],
          srcs := [PTX.Opnd.reg 8355, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 93) rfl

theorem code_5726 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5726]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1401, some 1402], srcs := [PTX.Opnd.reg 8465] } } :=
  codeSlice_at shardCode_ok (i := 94) rfl

theorem code_5727 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5727]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8466],
          srcs := [PTX.Opnd.reg 8357, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 95) rfl

theorem code_5728 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5728]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1403, some 1404], srcs := [PTX.Opnd.reg 8466] } } :=
  codeSlice_at shardCode_ok (i := 96) rfl

theorem code_5729 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5729]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8467],
          srcs := [PTX.Opnd.reg 8359, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 97) rfl

theorem code_5730 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5730]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1405, some 1406], srcs := [PTX.Opnd.reg 8467] } } :=
  codeSlice_at shardCode_ok (i := 98) rfl

theorem code_5731 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5731]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8468],
          srcs := [PTX.Opnd.reg 8361, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 99) rfl

theorem code_5732 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5732]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1407, some 1408], srcs := [PTX.Opnd.reg 8468] } } :=
  codeSlice_at shardCode_ok (i := 100) rfl

theorem code_5733 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5733]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8469],
          srcs := [PTX.Opnd.reg 8363, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 101) rfl

theorem code_5734 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5734]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1409, some 1410], srcs := [PTX.Opnd.reg 8469] } } :=
  codeSlice_at shardCode_ok (i := 102) rfl

theorem code_5735 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5735]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8470],
          srcs := [PTX.Opnd.reg 8365, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 103) rfl

theorem code_5736 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5736]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1411, some 1412], srcs := [PTX.Opnd.reg 8470] } } :=
  codeSlice_at shardCode_ok (i := 104) rfl

theorem code_5737 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5737]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8471],
          srcs := [PTX.Opnd.reg 8367, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 105) rfl

theorem code_5738 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5738]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1413, some 1414], srcs := [PTX.Opnd.reg 8471] } } :=
  codeSlice_at shardCode_ok (i := 106) rfl

theorem code_5739 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5739]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8472],
          srcs := [PTX.Opnd.reg 8369, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 107) rfl

theorem code_5740 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5740]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1415, some 1416], srcs := [PTX.Opnd.reg 8472] } } :=
  codeSlice_at shardCode_ok (i := 108) rfl

theorem code_5741 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5741]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8473],
          srcs := [PTX.Opnd.reg 8371, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 109) rfl

theorem code_5742 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5742]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1417, some 1418], srcs := [PTX.Opnd.reg 8473] } } :=
  codeSlice_at shardCode_ok (i := 110) rfl

theorem code_5743 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5743]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8474],
          srcs := [PTX.Opnd.reg 8373, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 111) rfl

theorem code_5744 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5744]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1419, some 1420], srcs := [PTX.Opnd.reg 8474] } } :=
  codeSlice_at shardCode_ok (i := 112) rfl

theorem code_5745 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5745]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8475],
          srcs := [PTX.Opnd.reg 8375, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 113) rfl

theorem code_5746 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5746]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1421, some 1422], srcs := [PTX.Opnd.reg 8475] } } :=
  codeSlice_at shardCode_ok (i := 114) rfl

theorem code_5747 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5747]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8476],
          srcs := [PTX.Opnd.reg 8377, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 115) rfl

theorem code_5748 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5748]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1423, some 1424], srcs := [PTX.Opnd.reg 8476] } } :=
  codeSlice_at shardCode_ok (i := 116) rfl

theorem code_5749 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5749]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8477],
          srcs := [PTX.Opnd.reg 8379, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 117) rfl

theorem code_5750 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5750]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1425, some 1426], srcs := [PTX.Opnd.reg 8477] } } :=
  codeSlice_at shardCode_ok (i := 118) rfl

theorem code_5751 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5751]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8478],
          srcs := [PTX.Opnd.reg 8381, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 119) rfl

theorem code_5752 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5752]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1427, some 1428], srcs := [PTX.Opnd.reg 8478] } } :=
  codeSlice_at shardCode_ok (i := 120) rfl

theorem code_5753 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5753]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8479],
          srcs := [PTX.Opnd.reg 8383, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 121) rfl

theorem code_5754 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5754]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1429, some 1430], srcs := [PTX.Opnd.reg 8479] } } :=
  codeSlice_at shardCode_ok (i := 122) rfl

theorem code_5755 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5755]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8480],
          srcs := [PTX.Opnd.reg 8385, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 123) rfl

theorem code_5756 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5756]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1431, some 1432], srcs := [PTX.Opnd.reg 8480] } } :=
  codeSlice_at shardCode_ok (i := 124) rfl

theorem code_5757 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5757]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8481],
          srcs := [PTX.Opnd.reg 8387, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 125) rfl

theorem code_5758 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5758]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1433, some 1434], srcs := [PTX.Opnd.reg 8481] } } :=
  codeSlice_at shardCode_ok (i := 126) rfl

theorem code_5759 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5759]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8482],
          srcs := [PTX.Opnd.reg 8389, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 127) rfl

theorem code_5760 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5760]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1435, some 1436], srcs := [PTX.Opnd.reg 8482] } } :=
  codeSlice_at shardCode_ok (i := 128) rfl

theorem code_5761 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5761]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8483],
          srcs := [PTX.Opnd.reg 8391, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 129) rfl

theorem code_5762 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5762]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1437, some 1438], srcs := [PTX.Opnd.reg 8483] } } :=
  codeSlice_at shardCode_ok (i := 130) rfl

theorem code_5763 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5763]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8484],
          srcs := [PTX.Opnd.reg 8393, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 131) rfl

theorem code_5764 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5764]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1439, some 1440], srcs := [PTX.Opnd.reg 8484] } } :=
  codeSlice_at shardCode_ok (i := 132) rfl

theorem code_5765 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5765]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8485],
          srcs := [PTX.Opnd.reg 8395, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 133) rfl

theorem code_5766 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5766]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1441, some 1442], srcs := [PTX.Opnd.reg 8485] } } :=
  codeSlice_at shardCode_ok (i := 134) rfl

theorem code_5767 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5767]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8486],
          srcs := [PTX.Opnd.reg 8397, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 135) rfl

theorem code_5768 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5768]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1443, some 1444], srcs := [PTX.Opnd.reg 8486] } } :=
  codeSlice_at shardCode_ok (i := 136) rfl

theorem code_5769 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5769]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8487],
          srcs := [PTX.Opnd.reg 8399, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 137) rfl

theorem code_5770 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5770]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1445, some 1446], srcs := [PTX.Opnd.reg 8487] } } :=
  codeSlice_at shardCode_ok (i := 138) rfl

theorem code_5771 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5771]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8488],
          srcs := [PTX.Opnd.reg 8401, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 139) rfl

theorem code_5772 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5772]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1447, some 1448], srcs := [PTX.Opnd.reg 8488] } } :=
  codeSlice_at shardCode_ok (i := 140) rfl

theorem code_5773 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5773]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8489],
          srcs := [PTX.Opnd.reg 8403, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 141) rfl

theorem code_5774 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5774]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1449, some 1450], srcs := [PTX.Opnd.reg 8489] } } :=
  codeSlice_at shardCode_ok (i := 142) rfl

theorem code_5775 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5775]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8490],
          srcs := [PTX.Opnd.reg 8405, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 143) rfl

theorem code_5776 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5776]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1451, some 1452], srcs := [PTX.Opnd.reg 8490] } } :=
  codeSlice_at shardCode_ok (i := 144) rfl

theorem code_5777 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5777]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8491],
          srcs := [PTX.Opnd.reg 8407, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 145) rfl

theorem code_5778 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5778]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1453, some 1454], srcs := [PTX.Opnd.reg 8491] } } :=
  codeSlice_at shardCode_ok (i := 146) rfl

theorem code_5779 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5779]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8492],
          srcs := [PTX.Opnd.reg 8409, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 147) rfl

theorem code_5780 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5780]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1455, some 1456], srcs := [PTX.Opnd.reg 8492] } } :=
  codeSlice_at shardCode_ok (i := 148) rfl

theorem code_5781 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5781]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8493],
          srcs := [PTX.Opnd.reg 8411, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 149) rfl

theorem code_5782 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5782]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1457, some 1458], srcs := [PTX.Opnd.reg 8493] } } :=
  codeSlice_at shardCode_ok (i := 150) rfl

theorem code_5783 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5783]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8494],
          srcs := [PTX.Opnd.reg 8413, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 151) rfl

theorem code_5784 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5784]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1459, some 1460], srcs := [PTX.Opnd.reg 8494] } } :=
  codeSlice_at shardCode_ok (i := 152) rfl

theorem code_5785 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5785]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8495],
          srcs := [PTX.Opnd.reg 8415, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 153) rfl

theorem code_5786 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5786]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1461, some 1462], srcs := [PTX.Opnd.reg 8495] } } :=
  codeSlice_at shardCode_ok (i := 154) rfl

theorem code_5787 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5787]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8496],
          srcs := [PTX.Opnd.reg 8417, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 155) rfl

theorem code_5788 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5788]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1463, some 1464], srcs := [PTX.Opnd.reg 8496] } } :=
  codeSlice_at shardCode_ok (i := 156) rfl

theorem code_5789 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5789]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8497],
          srcs := [PTX.Opnd.reg 8419, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 157) rfl

theorem code_5790 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5790]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1465, some 1466], srcs := [PTX.Opnd.reg 8497] } } :=
  codeSlice_at shardCode_ok (i := 158) rfl

theorem code_5791 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5791]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8498],
          srcs := [PTX.Opnd.reg 8421, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 159) rfl

theorem code_5792 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5792]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1467, some 1468], srcs := [PTX.Opnd.reg 8498] } } :=
  codeSlice_at shardCode_ok (i := 160) rfl

theorem code_5793 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5793]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8499],
          srcs := [PTX.Opnd.reg 8423, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 161) rfl

theorem code_5794 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5794]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1469, some 1470], srcs := [PTX.Opnd.reg 8499] } } :=
  codeSlice_at shardCode_ok (i := 162) rfl

theorem code_5795 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5795]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8500],
          srcs := [PTX.Opnd.reg 8425, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 163) rfl

theorem code_5796 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5796]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1471, some 1472], srcs := [PTX.Opnd.reg 8500] } } :=
  codeSlice_at shardCode_ok (i := 164) rfl

theorem code_5797 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5797]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8501],
          srcs := [PTX.Opnd.reg 8427, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 165) rfl

theorem code_5798 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5798]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1473, some 1474], srcs := [PTX.Opnd.reg 8501] } } :=
  codeSlice_at shardCode_ok (i := 166) rfl

theorem code_5799 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5799]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8502],
          srcs := [PTX.Opnd.reg 8429, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 167) rfl

theorem code_5800 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5800]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1475, some 1476], srcs := [PTX.Opnd.reg 8502] } } :=
  codeSlice_at shardCode_ok (i := 168) rfl

theorem code_5801 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5801]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8503],
          srcs := [PTX.Opnd.reg 8431, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 169) rfl

theorem code_5802 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5802]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1477, some 1478], srcs := [PTX.Opnd.reg 8503] } } :=
  codeSlice_at shardCode_ok (i := 170) rfl

theorem code_5803 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5803]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8504],
          srcs := [PTX.Opnd.reg 8433, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 171) rfl

theorem code_5804 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5804]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1479, some 1480], srcs := [PTX.Opnd.reg 8504] } } :=
  codeSlice_at shardCode_ok (i := 172) rfl

theorem code_5805 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5805]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8505],
          srcs := [PTX.Opnd.reg 8435, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 173) rfl

theorem code_5806 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5806]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1481, some 1482], srcs := [PTX.Opnd.reg 8505] } } :=
  codeSlice_at shardCode_ok (i := 174) rfl

theorem code_5807 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5807]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8506],
          srcs := [PTX.Opnd.reg 8437, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 175) rfl

theorem code_5808 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5808]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1483, some 1484], srcs := [PTX.Opnd.reg 8506] } } :=
  codeSlice_at shardCode_ok (i := 176) rfl

theorem code_5809 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5809]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8507],
          srcs := [PTX.Opnd.reg 8439, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 177) rfl

theorem code_5810 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5810]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1485, some 1486], srcs := [PTX.Opnd.reg 8507] } } :=
  codeSlice_at shardCode_ok (i := 178) rfl

theorem code_5811 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5811]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8508],
          srcs := [PTX.Opnd.reg 8441, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 179) rfl

theorem code_5812 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5812]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1487, some 1488], srcs := [PTX.Opnd.reg 8508] } } :=
  codeSlice_at shardCode_ok (i := 180) rfl

theorem code_5813 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5813]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8509],
          srcs := [PTX.Opnd.reg 8443, PTX.Opnd.reg 8445, PTX.Opnd.reg 8444] } } :=
  codeSlice_at shardCode_ok (i := 181) rfl

theorem code_5814 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5814]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1489, some 1490], srcs := [PTX.Opnd.reg 8509] } } :=
  codeSlice_at shardCode_ok (i := 182) rfl

theorem code_5815 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5815]? = some
    { guard := some (634, false), op := PTX.Op.bra 5977 false } :=
  codeSlice_at shardCode_ok (i := 183) rfl

theorem code_5816 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5816]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4573], srcs := [PTX.Opnd.reg 1363] } } :=
  codeSlice_at shardCode_ok (i := 184) rfl

theorem code_5817 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5817]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4574], srcs := [PTX.Opnd.reg 1364] } } :=
  codeSlice_at shardCode_ok (i := 185) rfl

theorem code_5818 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5818]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4575], srcs := [PTX.Opnd.reg 1365] } } :=
  codeSlice_at shardCode_ok (i := 186) rfl

theorem code_5819 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5819]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4576], srcs := [PTX.Opnd.reg 1366] } } :=
  codeSlice_at shardCode_ok (i := 187) rfl

theorem code_5820 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5820]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4577], srcs := [PTX.Opnd.reg 1367] } } :=
  codeSlice_at shardCode_ok (i := 188) rfl

theorem code_5821 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5821]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4578], srcs := [PTX.Opnd.reg 1368] } } :=
  codeSlice_at shardCode_ok (i := 189) rfl

theorem code_5822 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5822]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4579], srcs := [PTX.Opnd.reg 1369] } } :=
  codeSlice_at shardCode_ok (i := 190) rfl

theorem code_5823 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5823]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4580], srcs := [PTX.Opnd.reg 1370] } } :=
  codeSlice_at shardCode_ok (i := 191) rfl

theorem code_5824 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5824]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4581], srcs := [PTX.Opnd.reg 1371] } } :=
  codeSlice_at shardCode_ok (i := 192) rfl

theorem code_5825 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5825]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4582], srcs := [PTX.Opnd.reg 1372] } } :=
  codeSlice_at shardCode_ok (i := 193) rfl

theorem code_5826 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5826]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4583], srcs := [PTX.Opnd.reg 1373] } } :=
  codeSlice_at shardCode_ok (i := 194) rfl

theorem code_5827 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5827]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4584], srcs := [PTX.Opnd.reg 1374] } } :=
  codeSlice_at shardCode_ok (i := 195) rfl

theorem code_5828 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5828]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4585], srcs := [PTX.Opnd.reg 1375] } } :=
  codeSlice_at shardCode_ok (i := 196) rfl

theorem code_5829 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5829]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4586], srcs := [PTX.Opnd.reg 1376] } } :=
  codeSlice_at shardCode_ok (i := 197) rfl

theorem code_5830 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5830]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4587], srcs := [PTX.Opnd.reg 1377] } } :=
  codeSlice_at shardCode_ok (i := 198) rfl

theorem code_5831 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5831]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4588], srcs := [PTX.Opnd.reg 1378] } } :=
  codeSlice_at shardCode_ok (i := 199) rfl

theorem code_5832 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5832]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4589], srcs := [PTX.Opnd.reg 1379] } } :=
  codeSlice_at shardCode_ok (i := 200) rfl

theorem code_5833 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5833]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4590], srcs := [PTX.Opnd.reg 1380] } } :=
  codeSlice_at shardCode_ok (i := 201) rfl

theorem code_5834 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5834]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4591], srcs := [PTX.Opnd.reg 1381] } } :=
  codeSlice_at shardCode_ok (i := 202) rfl

theorem code_5835 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5835]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4592], srcs := [PTX.Opnd.reg 1382] } } :=
  codeSlice_at shardCode_ok (i := 203) rfl

theorem code_5836 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5836]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4593], srcs := [PTX.Opnd.reg 1383] } } :=
  codeSlice_at shardCode_ok (i := 204) rfl

theorem code_5837 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5837]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4594], srcs := [PTX.Opnd.reg 1384] } } :=
  codeSlice_at shardCode_ok (i := 205) rfl

theorem code_5838 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5838]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4595], srcs := [PTX.Opnd.reg 1385] } } :=
  codeSlice_at shardCode_ok (i := 206) rfl

theorem code_5839 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5839]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4596], srcs := [PTX.Opnd.reg 1386] } } :=
  codeSlice_at shardCode_ok (i := 207) rfl

theorem code_5840 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5840]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4597], srcs := [PTX.Opnd.reg 1387] } } :=
  codeSlice_at shardCode_ok (i := 208) rfl

theorem code_5841 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5841]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4598], srcs := [PTX.Opnd.reg 1388] } } :=
  codeSlice_at shardCode_ok (i := 209) rfl

theorem code_5842 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5842]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4599], srcs := [PTX.Opnd.reg 1389] } } :=
  codeSlice_at shardCode_ok (i := 210) rfl

theorem code_5843 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5843]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4600], srcs := [PTX.Opnd.reg 1390] } } :=
  codeSlice_at shardCode_ok (i := 211) rfl

theorem code_5844 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5844]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4601], srcs := [PTX.Opnd.reg 1391] } } :=
  codeSlice_at shardCode_ok (i := 212) rfl

theorem code_5845 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5845]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4602], srcs := [PTX.Opnd.reg 1392] } } :=
  codeSlice_at shardCode_ok (i := 213) rfl

theorem code_5846 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5846]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4603], srcs := [PTX.Opnd.reg 1393] } } :=
  codeSlice_at shardCode_ok (i := 214) rfl

theorem code_5847 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5847]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4604], srcs := [PTX.Opnd.reg 1394] } } :=
  codeSlice_at shardCode_ok (i := 215) rfl

theorem code_5848 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5848]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9572],
          srcs := [PTX.Opnd.reg 1489, PTX.Opnd.reg 1490] } } :=
  codeSlice_at shardCode_ok (i := 216) rfl

theorem code_5849 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5849]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9571],
          srcs := [PTX.Opnd.reg 1487, PTX.Opnd.reg 1488] } } :=
  codeSlice_at shardCode_ok (i := 217) rfl

theorem code_5850 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5850]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9570],
          srcs := [PTX.Opnd.reg 1485, PTX.Opnd.reg 1486] } } :=
  codeSlice_at shardCode_ok (i := 218) rfl

theorem code_5851 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5851]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9569],
          srcs := [PTX.Opnd.reg 1483, PTX.Opnd.reg 1484] } } :=
  codeSlice_at shardCode_ok (i := 219) rfl

theorem code_5852 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5852]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9568],
          srcs := [PTX.Opnd.reg 1481, PTX.Opnd.reg 1482] } } :=
  codeSlice_at shardCode_ok (i := 220) rfl

theorem code_5853 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5853]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9567],
          srcs := [PTX.Opnd.reg 1479, PTX.Opnd.reg 1480] } } :=
  codeSlice_at shardCode_ok (i := 221) rfl

theorem code_5854 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5854]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9566],
          srcs := [PTX.Opnd.reg 1477, PTX.Opnd.reg 1478] } } :=
  codeSlice_at shardCode_ok (i := 222) rfl

theorem code_5855 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5855]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9565],
          srcs := [PTX.Opnd.reg 1475, PTX.Opnd.reg 1476] } } :=
  codeSlice_at shardCode_ok (i := 223) rfl

theorem code_5856 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5856]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9564],
          srcs := [PTX.Opnd.reg 1473, PTX.Opnd.reg 1474] } } :=
  codeSlice_at shardCode_ok (i := 224) rfl

theorem code_5857 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5857]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9563],
          srcs := [PTX.Opnd.reg 1471, PTX.Opnd.reg 1472] } } :=
  codeSlice_at shardCode_ok (i := 225) rfl

theorem code_5858 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5858]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9562],
          srcs := [PTX.Opnd.reg 1469, PTX.Opnd.reg 1470] } } :=
  codeSlice_at shardCode_ok (i := 226) rfl

theorem code_5859 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5859]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9561],
          srcs := [PTX.Opnd.reg 1467, PTX.Opnd.reg 1468] } } :=
  codeSlice_at shardCode_ok (i := 227) rfl

theorem code_5860 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5860]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9560],
          srcs := [PTX.Opnd.reg 1465, PTX.Opnd.reg 1466] } } :=
  codeSlice_at shardCode_ok (i := 228) rfl

theorem code_5861 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5861]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9559],
          srcs := [PTX.Opnd.reg 1463, PTX.Opnd.reg 1464] } } :=
  codeSlice_at shardCode_ok (i := 229) rfl

theorem code_5862 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5862]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9558],
          srcs := [PTX.Opnd.reg 1461, PTX.Opnd.reg 1462] } } :=
  codeSlice_at shardCode_ok (i := 230) rfl

theorem code_5863 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5863]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9557],
          srcs := [PTX.Opnd.reg 1459, PTX.Opnd.reg 1460] } } :=
  codeSlice_at shardCode_ok (i := 231) rfl

theorem code_5864 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5864]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9588],
          srcs := [PTX.Opnd.reg 4603, PTX.Opnd.reg 4604] } } :=
  codeSlice_at shardCode_ok (i := 232) rfl

theorem code_5865 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5865]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9587],
          srcs := [PTX.Opnd.reg 4601, PTX.Opnd.reg 4602] } } :=
  codeSlice_at shardCode_ok (i := 233) rfl

theorem code_5866 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5866]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9586],
          srcs := [PTX.Opnd.reg 4599, PTX.Opnd.reg 4600] } } :=
  codeSlice_at shardCode_ok (i := 234) rfl

theorem code_5867 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5867]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9585],
          srcs := [PTX.Opnd.reg 4597, PTX.Opnd.reg 4598] } } :=
  codeSlice_at shardCode_ok (i := 235) rfl

theorem code_5868 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5868]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9584],
          srcs := [PTX.Opnd.reg 4595, PTX.Opnd.reg 4596] } } :=
  codeSlice_at shardCode_ok (i := 236) rfl

theorem code_5869 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5869]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9583],
          srcs := [PTX.Opnd.reg 4593, PTX.Opnd.reg 4594] } } :=
  codeSlice_at shardCode_ok (i := 237) rfl

theorem code_5870 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5870]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9582],
          srcs := [PTX.Opnd.reg 4591, PTX.Opnd.reg 4592] } } :=
  codeSlice_at shardCode_ok (i := 238) rfl

theorem code_5871 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5871]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9581],
          srcs := [PTX.Opnd.reg 4589, PTX.Opnd.reg 4590] } } :=
  codeSlice_at shardCode_ok (i := 239) rfl

theorem code_5872 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5872]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9580],
          srcs := [PTX.Opnd.reg 4587, PTX.Opnd.reg 4588] } } :=
  codeSlice_at shardCode_ok (i := 240) rfl

theorem code_5873 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5873]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9579],
          srcs := [PTX.Opnd.reg 4585, PTX.Opnd.reg 4586] } } :=
  codeSlice_at shardCode_ok (i := 241) rfl

theorem code_5874 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5874]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9578],
          srcs := [PTX.Opnd.reg 4583, PTX.Opnd.reg 4584] } } :=
  codeSlice_at shardCode_ok (i := 242) rfl

theorem code_5875 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5875]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9577],
          srcs := [PTX.Opnd.reg 4581, PTX.Opnd.reg 4582] } } :=
  codeSlice_at shardCode_ok (i := 243) rfl

theorem code_5876 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5876]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9576],
          srcs := [PTX.Opnd.reg 4579, PTX.Opnd.reg 4580] } } :=
  codeSlice_at shardCode_ok (i := 244) rfl

theorem code_5877 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5877]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9575],
          srcs := [PTX.Opnd.reg 4577, PTX.Opnd.reg 4578] } } :=
  codeSlice_at shardCode_ok (i := 245) rfl

theorem code_5878 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5878]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9574],
          srcs := [PTX.Opnd.reg 4575, PTX.Opnd.reg 4576] } } :=
  codeSlice_at shardCode_ok (i := 246) rfl

theorem code_5879 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5879]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9573],
          srcs := [PTX.Opnd.reg 4573, PTX.Opnd.reg 4574] } } :=
  codeSlice_at shardCode_ok (i := 247) rfl

theorem code_5880 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5880]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4605], srcs := [PTX.Opnd.reg 1395] } } :=
  codeSlice_at shardCode_ok (i := 248) rfl

theorem code_5881 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5881]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4606], srcs := [PTX.Opnd.reg 1396] } } :=
  codeSlice_at shardCode_ok (i := 249) rfl

theorem code_5882 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5882]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9589],
          srcs := [PTX.Opnd.reg 4605, PTX.Opnd.reg 4606] } } :=
  codeSlice_at shardCode_ok (i := 250) rfl

theorem code_5883 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5883]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4607], srcs := [PTX.Opnd.reg 1397] } } :=
  codeSlice_at shardCode_ok (i := 251) rfl

theorem code_5884 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5884]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4608], srcs := [PTX.Opnd.reg 1398] } } :=
  codeSlice_at shardCode_ok (i := 252) rfl

theorem code_5885 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5885]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9590],
          srcs := [PTX.Opnd.reg 4607, PTX.Opnd.reg 4608] } } :=
  codeSlice_at shardCode_ok (i := 253) rfl

theorem code_5886 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5886]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4609], srcs := [PTX.Opnd.reg 1399] } } :=
  codeSlice_at shardCode_ok (i := 254) rfl

theorem code_5887 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5887]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4610], srcs := [PTX.Opnd.reg 1400] } } :=
  codeSlice_at shardCode_ok (i := 255) rfl

theorem code_5888 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5888]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9591],
          srcs := [PTX.Opnd.reg 4609, PTX.Opnd.reg 4610] } } :=
  codeSlice_at shardCode_ok (i := 256) rfl

theorem code_5889 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5889]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4611], srcs := [PTX.Opnd.reg 1401] } } :=
  codeSlice_at shardCode_ok (i := 257) rfl

theorem code_5890 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5890]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4612], srcs := [PTX.Opnd.reg 1402] } } :=
  codeSlice_at shardCode_ok (i := 258) rfl

theorem code_5891 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5891]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9592],
          srcs := [PTX.Opnd.reg 4611, PTX.Opnd.reg 4612] } } :=
  codeSlice_at shardCode_ok (i := 259) rfl

theorem code_5892 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5892]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4613], srcs := [PTX.Opnd.reg 1403] } } :=
  codeSlice_at shardCode_ok (i := 260) rfl

theorem code_5893 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5893]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4614], srcs := [PTX.Opnd.reg 1404] } } :=
  codeSlice_at shardCode_ok (i := 261) rfl

theorem code_5894 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5894]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9593],
          srcs := [PTX.Opnd.reg 4613, PTX.Opnd.reg 4614] } } :=
  codeSlice_at shardCode_ok (i := 262) rfl

theorem code_5895 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5895]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4615], srcs := [PTX.Opnd.reg 1405] } } :=
  codeSlice_at shardCode_ok (i := 263) rfl

theorem code_5896 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5896]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4616], srcs := [PTX.Opnd.reg 1406] } } :=
  codeSlice_at shardCode_ok (i := 264) rfl

theorem code_5897 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5897]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9594],
          srcs := [PTX.Opnd.reg 4615, PTX.Opnd.reg 4616] } } :=
  codeSlice_at shardCode_ok (i := 265) rfl

theorem code_5898 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5898]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4617], srcs := [PTX.Opnd.reg 1407] } } :=
  codeSlice_at shardCode_ok (i := 266) rfl

theorem code_5899 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5899]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4618], srcs := [PTX.Opnd.reg 1408] } } :=
  codeSlice_at shardCode_ok (i := 267) rfl

theorem code_5900 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5900]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9595],
          srcs := [PTX.Opnd.reg 4617, PTX.Opnd.reg 4618] } } :=
  codeSlice_at shardCode_ok (i := 268) rfl

theorem code_5901 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5901]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4619], srcs := [PTX.Opnd.reg 1409] } } :=
  codeSlice_at shardCode_ok (i := 269) rfl

theorem code_5902 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5902]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4620], srcs := [PTX.Opnd.reg 1410] } } :=
  codeSlice_at shardCode_ok (i := 270) rfl

theorem code_5903 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5903]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9596],
          srcs := [PTX.Opnd.reg 4619, PTX.Opnd.reg 4620] } } :=
  codeSlice_at shardCode_ok (i := 271) rfl

theorem code_5904 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5904]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4621], srcs := [PTX.Opnd.reg 1411] } } :=
  codeSlice_at shardCode_ok (i := 272) rfl

theorem code_5905 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5905]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4622], srcs := [PTX.Opnd.reg 1412] } } :=
  codeSlice_at shardCode_ok (i := 273) rfl

theorem code_5906 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5906]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9597],
          srcs := [PTX.Opnd.reg 4621, PTX.Opnd.reg 4622] } } :=
  codeSlice_at shardCode_ok (i := 274) rfl

theorem code_5907 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5907]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4623], srcs := [PTX.Opnd.reg 1413] } } :=
  codeSlice_at shardCode_ok (i := 275) rfl

theorem code_5908 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5908]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4624], srcs := [PTX.Opnd.reg 1414] } } :=
  codeSlice_at shardCode_ok (i := 276) rfl

theorem code_5909 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5909]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9598],
          srcs := [PTX.Opnd.reg 4623, PTX.Opnd.reg 4624] } } :=
  codeSlice_at shardCode_ok (i := 277) rfl

theorem code_5910 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5910]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4625], srcs := [PTX.Opnd.reg 1415] } } :=
  codeSlice_at shardCode_ok (i := 278) rfl

theorem code_5911 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5911]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4626], srcs := [PTX.Opnd.reg 1416] } } :=
  codeSlice_at shardCode_ok (i := 279) rfl

theorem code_5912 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5912]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9599],
          srcs := [PTX.Opnd.reg 4625, PTX.Opnd.reg 4626] } } :=
  codeSlice_at shardCode_ok (i := 280) rfl

theorem code_5913 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5913]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4627], srcs := [PTX.Opnd.reg 1417] } } :=
  codeSlice_at shardCode_ok (i := 281) rfl

theorem code_5914 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5914]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4628], srcs := [PTX.Opnd.reg 1418] } } :=
  codeSlice_at shardCode_ok (i := 282) rfl

theorem code_5915 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5915]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9600],
          srcs := [PTX.Opnd.reg 4627, PTX.Opnd.reg 4628] } } :=
  codeSlice_at shardCode_ok (i := 283) rfl

theorem code_5916 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5916]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4629], srcs := [PTX.Opnd.reg 1419] } } :=
  codeSlice_at shardCode_ok (i := 284) rfl

theorem code_5917 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5917]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4630], srcs := [PTX.Opnd.reg 1420] } } :=
  codeSlice_at shardCode_ok (i := 285) rfl

theorem code_5918 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5918]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9601],
          srcs := [PTX.Opnd.reg 4629, PTX.Opnd.reg 4630] } } :=
  codeSlice_at shardCode_ok (i := 286) rfl

theorem code_5919 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5919]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4631], srcs := [PTX.Opnd.reg 1421] } } :=
  codeSlice_at shardCode_ok (i := 287) rfl

theorem code_5920 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5920]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4632], srcs := [PTX.Opnd.reg 1422] } } :=
  codeSlice_at shardCode_ok (i := 288) rfl

theorem code_5921 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5921]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9602],
          srcs := [PTX.Opnd.reg 4631, PTX.Opnd.reg 4632] } } :=
  codeSlice_at shardCode_ok (i := 289) rfl

theorem code_5922 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5922]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4633], srcs := [PTX.Opnd.reg 1423] } } :=
  codeSlice_at shardCode_ok (i := 290) rfl

theorem code_5923 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5923]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4634], srcs := [PTX.Opnd.reg 1424] } } :=
  codeSlice_at shardCode_ok (i := 291) rfl

theorem code_5924 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5924]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9603],
          srcs := [PTX.Opnd.reg 4633, PTX.Opnd.reg 4634] } } :=
  codeSlice_at shardCode_ok (i := 292) rfl

theorem code_5925 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5925]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4635], srcs := [PTX.Opnd.reg 1425] } } :=
  codeSlice_at shardCode_ok (i := 293) rfl

theorem code_5926 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5926]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4636], srcs := [PTX.Opnd.reg 1426] } } :=
  codeSlice_at shardCode_ok (i := 294) rfl

theorem code_5927 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5927]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9604],
          srcs := [PTX.Opnd.reg 4635, PTX.Opnd.reg 4636] } } :=
  codeSlice_at shardCode_ok (i := 295) rfl

theorem code_5928 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5928]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4637], srcs := [PTX.Opnd.reg 1427] } } :=
  codeSlice_at shardCode_ok (i := 296) rfl

theorem code_5929 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5929]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4638], srcs := [PTX.Opnd.reg 1428] } } :=
  codeSlice_at shardCode_ok (i := 297) rfl

theorem code_5930 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5930]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9541],
          srcs := [PTX.Opnd.reg 4637, PTX.Opnd.reg 4638] } } :=
  codeSlice_at shardCode_ok (i := 298) rfl

theorem code_5931 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5931]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4639], srcs := [PTX.Opnd.reg 1429] } } :=
  codeSlice_at shardCode_ok (i := 299) rfl

theorem code_5932 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5932]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4640], srcs := [PTX.Opnd.reg 1430] } } :=
  codeSlice_at shardCode_ok (i := 300) rfl

theorem code_5933 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5933]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9542],
          srcs := [PTX.Opnd.reg 4639, PTX.Opnd.reg 4640] } } :=
  codeSlice_at shardCode_ok (i := 301) rfl

theorem code_5934 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5934]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4641], srcs := [PTX.Opnd.reg 1431] } } :=
  codeSlice_at shardCode_ok (i := 302) rfl

theorem code_5935 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5935]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4642], srcs := [PTX.Opnd.reg 1432] } } :=
  codeSlice_at shardCode_ok (i := 303) rfl

theorem code_5936 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5936]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9543],
          srcs := [PTX.Opnd.reg 4641, PTX.Opnd.reg 4642] } } :=
  codeSlice_at shardCode_ok (i := 304) rfl

theorem code_5937 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5937]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4643], srcs := [PTX.Opnd.reg 1433] } } :=
  codeSlice_at shardCode_ok (i := 305) rfl

theorem code_5938 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5938]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4644], srcs := [PTX.Opnd.reg 1434] } } :=
  codeSlice_at shardCode_ok (i := 306) rfl

theorem code_5939 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5939]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9544],
          srcs := [PTX.Opnd.reg 4643, PTX.Opnd.reg 4644] } } :=
  codeSlice_at shardCode_ok (i := 307) rfl

theorem code_5940 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5940]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4645], srcs := [PTX.Opnd.reg 1435] } } :=
  codeSlice_at shardCode_ok (i := 308) rfl

theorem code_5941 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5941]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4646], srcs := [PTX.Opnd.reg 1436] } } :=
  codeSlice_at shardCode_ok (i := 309) rfl

theorem code_5942 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5942]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9545],
          srcs := [PTX.Opnd.reg 4645, PTX.Opnd.reg 4646] } } :=
  codeSlice_at shardCode_ok (i := 310) rfl

theorem code_5943 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5943]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4647], srcs := [PTX.Opnd.reg 1437] } } :=
  codeSlice_at shardCode_ok (i := 311) rfl

theorem code_5944 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5944]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4648], srcs := [PTX.Opnd.reg 1438] } } :=
  codeSlice_at shardCode_ok (i := 312) rfl

theorem code_5945 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5945]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9546],
          srcs := [PTX.Opnd.reg 4647, PTX.Opnd.reg 4648] } } :=
  codeSlice_at shardCode_ok (i := 313) rfl

theorem code_5946 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5946]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4649], srcs := [PTX.Opnd.reg 1439] } } :=
  codeSlice_at shardCode_ok (i := 314) rfl

theorem code_5947 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5947]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4650], srcs := [PTX.Opnd.reg 1440] } } :=
  codeSlice_at shardCode_ok (i := 315) rfl

theorem code_5948 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5948]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9547],
          srcs := [PTX.Opnd.reg 4649, PTX.Opnd.reg 4650] } } :=
  codeSlice_at shardCode_ok (i := 316) rfl

theorem code_5949 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5949]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4651], srcs := [PTX.Opnd.reg 1441] } } :=
  codeSlice_at shardCode_ok (i := 317) rfl

theorem code_5950 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5950]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4652], srcs := [PTX.Opnd.reg 1442] } } :=
  codeSlice_at shardCode_ok (i := 318) rfl

theorem code_5951 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5951]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9548],
          srcs := [PTX.Opnd.reg 4651, PTX.Opnd.reg 4652] } } :=
  codeSlice_at shardCode_ok (i := 319) rfl

theorem code_5952 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5952]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4653], srcs := [PTX.Opnd.reg 1443] } } :=
  codeSlice_at shardCode_ok (i := 320) rfl

theorem code_5953 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5953]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4654], srcs := [PTX.Opnd.reg 1444] } } :=
  codeSlice_at shardCode_ok (i := 321) rfl

theorem code_5954 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5954]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9549],
          srcs := [PTX.Opnd.reg 4653, PTX.Opnd.reg 4654] } } :=
  codeSlice_at shardCode_ok (i := 322) rfl

theorem code_5955 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5955]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4655], srcs := [PTX.Opnd.reg 1445] } } :=
  codeSlice_at shardCode_ok (i := 323) rfl

theorem code_5956 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5956]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4656], srcs := [PTX.Opnd.reg 1446] } } :=
  codeSlice_at shardCode_ok (i := 324) rfl

theorem code_5957 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5957]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9550],
          srcs := [PTX.Opnd.reg 4655, PTX.Opnd.reg 4656] } } :=
  codeSlice_at shardCode_ok (i := 325) rfl

theorem code_5958 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5958]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4657], srcs := [PTX.Opnd.reg 1447] } } :=
  codeSlice_at shardCode_ok (i := 326) rfl

theorem code_5959 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5959]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4658], srcs := [PTX.Opnd.reg 1448] } } :=
  codeSlice_at shardCode_ok (i := 327) rfl

theorem code_5960 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5960]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9551],
          srcs := [PTX.Opnd.reg 4657, PTX.Opnd.reg 4658] } } :=
  codeSlice_at shardCode_ok (i := 328) rfl

theorem code_5961 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5961]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4659], srcs := [PTX.Opnd.reg 1449] } } :=
  codeSlice_at shardCode_ok (i := 329) rfl

theorem code_5962 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5962]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4660], srcs := [PTX.Opnd.reg 1450] } } :=
  codeSlice_at shardCode_ok (i := 330) rfl

theorem code_5963 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5963]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9552],
          srcs := [PTX.Opnd.reg 4659, PTX.Opnd.reg 4660] } } :=
  codeSlice_at shardCode_ok (i := 331) rfl

theorem code_5964 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5964]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4661], srcs := [PTX.Opnd.reg 1451] } } :=
  codeSlice_at shardCode_ok (i := 332) rfl

theorem code_5965 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5965]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4662], srcs := [PTX.Opnd.reg 1452] } } :=
  codeSlice_at shardCode_ok (i := 333) rfl

theorem code_5966 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5966]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9553],
          srcs := [PTX.Opnd.reg 4661, PTX.Opnd.reg 4662] } } :=
  codeSlice_at shardCode_ok (i := 334) rfl

theorem code_5967 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5967]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4663], srcs := [PTX.Opnd.reg 1453] } } :=
  codeSlice_at shardCode_ok (i := 335) rfl

theorem code_5968 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5968]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4664], srcs := [PTX.Opnd.reg 1454] } } :=
  codeSlice_at shardCode_ok (i := 336) rfl

theorem code_5969 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5969]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9554],
          srcs := [PTX.Opnd.reg 4663, PTX.Opnd.reg 4664] } } :=
  codeSlice_at shardCode_ok (i := 337) rfl

theorem code_5970 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5970]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4665], srcs := [PTX.Opnd.reg 1455] } } :=
  codeSlice_at shardCode_ok (i := 338) rfl

theorem code_5971 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5971]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4666], srcs := [PTX.Opnd.reg 1456] } } :=
  codeSlice_at shardCode_ok (i := 339) rfl

theorem code_5972 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5972]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9555],
          srcs := [PTX.Opnd.reg 4665, PTX.Opnd.reg 4666] } } :=
  codeSlice_at shardCode_ok (i := 340) rfl

theorem code_5973 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5973]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4667], srcs := [PTX.Opnd.reg 1457] } } :=
  codeSlice_at shardCode_ok (i := 341) rfl

theorem code_5974 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5974]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 7252], srcs := [PTX.Opnd.reg 1458] } } :=
  codeSlice_at shardCode_ok (i := 342) rfl

theorem code_5975 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5975]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9556],
          srcs := [PTX.Opnd.reg 4667, PTX.Opnd.reg 1458] } } :=
  codeSlice_at shardCode_ok (i := 343) rfl

theorem code_5976 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5976]? = some
    { guard := none, op := PTX.Op.bra 6299 true } :=
  codeSlice_at shardCode_ok (i := 344) rfl

theorem code_5977 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5977]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4715], srcs := [PTX.Opnd.reg 1363] } } :=
  codeSlice_at shardCode_ok (i := 345) rfl

theorem code_5978 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5978]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4716], srcs := [PTX.Opnd.reg 1364] } } :=
  codeSlice_at shardCode_ok (i := 346) rfl

theorem code_5979 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5979]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4717], srcs := [PTX.Opnd.reg 1365] } } :=
  codeSlice_at shardCode_ok (i := 347) rfl

theorem code_5980 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5980]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4718], srcs := [PTX.Opnd.reg 1366] } } :=
  codeSlice_at shardCode_ok (i := 348) rfl

theorem code_5981 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5981]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4719], srcs := [PTX.Opnd.reg 1367] } } :=
  codeSlice_at shardCode_ok (i := 349) rfl

theorem code_5982 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5982]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4720], srcs := [PTX.Opnd.reg 1368] } } :=
  codeSlice_at shardCode_ok (i := 350) rfl

theorem code_5983 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5983]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4721], srcs := [PTX.Opnd.reg 1369] } } :=
  codeSlice_at shardCode_ok (i := 351) rfl

theorem code_5984 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5984]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4722], srcs := [PTX.Opnd.reg 1370] } } :=
  codeSlice_at shardCode_ok (i := 352) rfl

theorem code_5985 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5985]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4723], srcs := [PTX.Opnd.reg 1371] } } :=
  codeSlice_at shardCode_ok (i := 353) rfl

theorem code_5986 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5986]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4724], srcs := [PTX.Opnd.reg 1372] } } :=
  codeSlice_at shardCode_ok (i := 354) rfl

theorem code_5987 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5987]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4725], srcs := [PTX.Opnd.reg 1373] } } :=
  codeSlice_at shardCode_ok (i := 355) rfl

theorem code_5988 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5988]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4726], srcs := [PTX.Opnd.reg 1374] } } :=
  codeSlice_at shardCode_ok (i := 356) rfl

theorem code_5989 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5989]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4727], srcs := [PTX.Opnd.reg 1375] } } :=
  codeSlice_at shardCode_ok (i := 357) rfl

theorem code_5990 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5990]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4728], srcs := [PTX.Opnd.reg 1376] } } :=
  codeSlice_at shardCode_ok (i := 358) rfl

theorem code_5991 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5991]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4729], srcs := [PTX.Opnd.reg 1377] } } :=
  codeSlice_at shardCode_ok (i := 359) rfl

theorem code_5992 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5992]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4730], srcs := [PTX.Opnd.reg 1378] } } :=
  codeSlice_at shardCode_ok (i := 360) rfl

theorem code_5993 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5993]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4731], srcs := [PTX.Opnd.reg 1379] } } :=
  codeSlice_at shardCode_ok (i := 361) rfl

theorem code_5994 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5994]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4732], srcs := [PTX.Opnd.reg 1380] } } :=
  codeSlice_at shardCode_ok (i := 362) rfl

theorem code_5995 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5995]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4733], srcs := [PTX.Opnd.reg 1381] } } :=
  codeSlice_at shardCode_ok (i := 363) rfl

theorem code_5996 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5996]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4734], srcs := [PTX.Opnd.reg 1382] } } :=
  codeSlice_at shardCode_ok (i := 364) rfl

theorem code_5997 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5997]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4735], srcs := [PTX.Opnd.reg 1383] } } :=
  codeSlice_at shardCode_ok (i := 365) rfl

theorem code_5998 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5998]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4736], srcs := [PTX.Opnd.reg 1384] } } :=
  codeSlice_at shardCode_ok (i := 366) rfl

theorem code_5999 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5999]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4737], srcs := [PTX.Opnd.reg 1385] } } :=
  codeSlice_at shardCode_ok (i := 367) rfl

theorem code_6000 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6000]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4738], srcs := [PTX.Opnd.reg 1386] } } :=
  codeSlice_at shardCode_ok (i := 368) rfl

theorem code_6001 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6001]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4739], srcs := [PTX.Opnd.reg 1387] } } :=
  codeSlice_at shardCode_ok (i := 369) rfl

theorem code_6002 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6002]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4740], srcs := [PTX.Opnd.reg 1388] } } :=
  codeSlice_at shardCode_ok (i := 370) rfl

theorem code_6003 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6003]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4741], srcs := [PTX.Opnd.reg 1389] } } :=
  codeSlice_at shardCode_ok (i := 371) rfl

theorem code_6004 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6004]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4742], srcs := [PTX.Opnd.reg 1390] } } :=
  codeSlice_at shardCode_ok (i := 372) rfl

theorem code_6005 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6005]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4743], srcs := [PTX.Opnd.reg 1391] } } :=
  codeSlice_at shardCode_ok (i := 373) rfl

theorem code_6006 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6006]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4744], srcs := [PTX.Opnd.reg 1392] } } :=
  codeSlice_at shardCode_ok (i := 374) rfl

theorem code_6007 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6007]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4745], srcs := [PTX.Opnd.reg 1393] } } :=
  codeSlice_at shardCode_ok (i := 375) rfl

theorem code_6008 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6008]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4746], srcs := [PTX.Opnd.reg 1394] } } :=
  codeSlice_at shardCode_ok (i := 376) rfl

theorem code_6009 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6009]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9572],
          srcs := [PTX.Opnd.reg 1489, PTX.Opnd.reg 1490] } } :=
  codeSlice_at shardCode_ok (i := 377) rfl

theorem code_6010 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6010]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9571],
          srcs := [PTX.Opnd.reg 1487, PTX.Opnd.reg 1488] } } :=
  codeSlice_at shardCode_ok (i := 378) rfl

theorem code_6011 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6011]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9570],
          srcs := [PTX.Opnd.reg 1485, PTX.Opnd.reg 1486] } } :=
  codeSlice_at shardCode_ok (i := 379) rfl

theorem code_6012 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6012]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9569],
          srcs := [PTX.Opnd.reg 1483, PTX.Opnd.reg 1484] } } :=
  codeSlice_at shardCode_ok (i := 380) rfl

theorem code_6013 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6013]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9568],
          srcs := [PTX.Opnd.reg 1481, PTX.Opnd.reg 1482] } } :=
  codeSlice_at shardCode_ok (i := 381) rfl

theorem code_6014 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6014]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9567],
          srcs := [PTX.Opnd.reg 1479, PTX.Opnd.reg 1480] } } :=
  codeSlice_at shardCode_ok (i := 382) rfl

theorem code_6015 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6015]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9566],
          srcs := [PTX.Opnd.reg 1477, PTX.Opnd.reg 1478] } } :=
  codeSlice_at shardCode_ok (i := 383) rfl

theorem code_6016 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6016]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9565],
          srcs := [PTX.Opnd.reg 1475, PTX.Opnd.reg 1476] } } :=
  codeSlice_at shardCode_ok (i := 384) rfl

theorem code_6017 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6017]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9564],
          srcs := [PTX.Opnd.reg 1473, PTX.Opnd.reg 1474] } } :=
  codeSlice_at shardCode_ok (i := 385) rfl

theorem code_6018 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6018]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9563],
          srcs := [PTX.Opnd.reg 1471, PTX.Opnd.reg 1472] } } :=
  codeSlice_at shardCode_ok (i := 386) rfl

theorem code_6019 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6019]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9562],
          srcs := [PTX.Opnd.reg 1469, PTX.Opnd.reg 1470] } } :=
  codeSlice_at shardCode_ok (i := 387) rfl

theorem code_6020 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6020]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9561],
          srcs := [PTX.Opnd.reg 1467, PTX.Opnd.reg 1468] } } :=
  codeSlice_at shardCode_ok (i := 388) rfl

theorem code_6021 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6021]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9560],
          srcs := [PTX.Opnd.reg 1465, PTX.Opnd.reg 1466] } } :=
  codeSlice_at shardCode_ok (i := 389) rfl

theorem code_6022 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6022]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9559],
          srcs := [PTX.Opnd.reg 1463, PTX.Opnd.reg 1464] } } :=
  codeSlice_at shardCode_ok (i := 390) rfl

theorem code_6023 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6023]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9558],
          srcs := [PTX.Opnd.reg 1461, PTX.Opnd.reg 1462] } } :=
  codeSlice_at shardCode_ok (i := 391) rfl

theorem code_6024 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6024]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9557],
          srcs := [PTX.Opnd.reg 1459, PTX.Opnd.reg 1460] } } :=
  codeSlice_at shardCode_ok (i := 392) rfl

theorem code_6025 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6025]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9588],
          srcs := [PTX.Opnd.reg 4745, PTX.Opnd.reg 4746] } } :=
  codeSlice_at shardCode_ok (i := 393) rfl

theorem code_6026 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6026]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9587],
          srcs := [PTX.Opnd.reg 4743, PTX.Opnd.reg 4744] } } :=
  codeSlice_at shardCode_ok (i := 394) rfl

theorem code_6027 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6027]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9586],
          srcs := [PTX.Opnd.reg 4741, PTX.Opnd.reg 4742] } } :=
  codeSlice_at shardCode_ok (i := 395) rfl

theorem code_6028 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6028]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9585],
          srcs := [PTX.Opnd.reg 4739, PTX.Opnd.reg 4740] } } :=
  codeSlice_at shardCode_ok (i := 396) rfl

theorem code_6029 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6029]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9584],
          srcs := [PTX.Opnd.reg 4737, PTX.Opnd.reg 4738] } } :=
  codeSlice_at shardCode_ok (i := 397) rfl

theorem code_6030 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6030]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9583],
          srcs := [PTX.Opnd.reg 4735, PTX.Opnd.reg 4736] } } :=
  codeSlice_at shardCode_ok (i := 398) rfl

theorem code_6031 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6031]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9582],
          srcs := [PTX.Opnd.reg 4733, PTX.Opnd.reg 4734] } } :=
  codeSlice_at shardCode_ok (i := 399) rfl

theorem code_6032 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6032]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9581],
          srcs := [PTX.Opnd.reg 4731, PTX.Opnd.reg 4732] } } :=
  codeSlice_at shardCode_ok (i := 400) (by kernel_rfl)

theorem code_6033 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6033]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9580],
          srcs := [PTX.Opnd.reg 4729, PTX.Opnd.reg 4730] } } :=
  codeSlice_at shardCode_ok (i := 401) (by kernel_rfl)

theorem code_6034 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6034]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9579],
          srcs := [PTX.Opnd.reg 4727, PTX.Opnd.reg 4728] } } :=
  codeSlice_at shardCode_ok (i := 402) (by kernel_rfl)

theorem code_6035 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6035]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9578],
          srcs := [PTX.Opnd.reg 4725, PTX.Opnd.reg 4726] } } :=
  codeSlice_at shardCode_ok (i := 403) (by kernel_rfl)

theorem code_6036 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6036]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9577],
          srcs := [PTX.Opnd.reg 4723, PTX.Opnd.reg 4724] } } :=
  codeSlice_at shardCode_ok (i := 404) (by kernel_rfl)

theorem code_6037 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6037]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9576],
          srcs := [PTX.Opnd.reg 4721, PTX.Opnd.reg 4722] } } :=
  codeSlice_at shardCode_ok (i := 405) (by kernel_rfl)

theorem code_6038 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6038]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9575],
          srcs := [PTX.Opnd.reg 4719, PTX.Opnd.reg 4720] } } :=
  codeSlice_at shardCode_ok (i := 406) (by kernel_rfl)

theorem code_6039 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6039]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9574],
          srcs := [PTX.Opnd.reg 4717, PTX.Opnd.reg 4718] } } :=
  codeSlice_at shardCode_ok (i := 407) (by kernel_rfl)

theorem code_6040 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6040]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9573],
          srcs := [PTX.Opnd.reg 4715, PTX.Opnd.reg 4716] } } :=
  codeSlice_at shardCode_ok (i := 408) (by kernel_rfl)

theorem code_6041 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6041]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4747], srcs := [PTX.Opnd.reg 1395] } } :=
  codeSlice_at shardCode_ok (i := 409) (by kernel_rfl)

theorem code_6042 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6042]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4748], srcs := [PTX.Opnd.reg 1396] } } :=
  codeSlice_at shardCode_ok (i := 410) (by kernel_rfl)

theorem code_6043 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6043]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9589],
          srcs := [PTX.Opnd.reg 4747, PTX.Opnd.reg 4748] } } :=
  codeSlice_at shardCode_ok (i := 411) (by kernel_rfl)

theorem code_6044 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6044]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4749], srcs := [PTX.Opnd.reg 1397] } } :=
  codeSlice_at shardCode_ok (i := 412) (by kernel_rfl)

theorem code_6045 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6045]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4750], srcs := [PTX.Opnd.reg 1398] } } :=
  codeSlice_at shardCode_ok (i := 413) (by kernel_rfl)

theorem code_6046 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6046]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9590],
          srcs := [PTX.Opnd.reg 4749, PTX.Opnd.reg 4750] } } :=
  codeSlice_at shardCode_ok (i := 414) (by kernel_rfl)

theorem code_6047 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6047]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4751], srcs := [PTX.Opnd.reg 1399] } } :=
  codeSlice_at shardCode_ok (i := 415) (by kernel_rfl)

theorem code_6048 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6048]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4752], srcs := [PTX.Opnd.reg 1400] } } :=
  codeSlice_at shardCode_ok (i := 416) (by kernel_rfl)

theorem code_6049 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6049]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9591],
          srcs := [PTX.Opnd.reg 4751, PTX.Opnd.reg 4752] } } :=
  codeSlice_at shardCode_ok (i := 417) (by kernel_rfl)

theorem code_6050 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6050]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4753], srcs := [PTX.Opnd.reg 1401] } } :=
  codeSlice_at shardCode_ok (i := 418) (by kernel_rfl)

theorem code_6051 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6051]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4754], srcs := [PTX.Opnd.reg 1402] } } :=
  codeSlice_at shardCode_ok (i := 419) (by kernel_rfl)

theorem code_6052 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6052]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9592],
          srcs := [PTX.Opnd.reg 4753, PTX.Opnd.reg 4754] } } :=
  codeSlice_at shardCode_ok (i := 420) (by kernel_rfl)

theorem code_6053 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6053]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4755], srcs := [PTX.Opnd.reg 1403] } } :=
  codeSlice_at shardCode_ok (i := 421) (by kernel_rfl)

theorem code_6054 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6054]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4756], srcs := [PTX.Opnd.reg 1404] } } :=
  codeSlice_at shardCode_ok (i := 422) (by kernel_rfl)

theorem code_6055 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6055]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9593],
          srcs := [PTX.Opnd.reg 4755, PTX.Opnd.reg 4756] } } :=
  codeSlice_at shardCode_ok (i := 423) (by kernel_rfl)

theorem code_6056 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6056]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4757], srcs := [PTX.Opnd.reg 1405] } } :=
  codeSlice_at shardCode_ok (i := 424) (by kernel_rfl)

theorem code_6057 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6057]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4758], srcs := [PTX.Opnd.reg 1406] } } :=
  codeSlice_at shardCode_ok (i := 425) (by kernel_rfl)

theorem code_6058 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6058]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9594],
          srcs := [PTX.Opnd.reg 4757, PTX.Opnd.reg 4758] } } :=
  codeSlice_at shardCode_ok (i := 426) (by kernel_rfl)

theorem code_6059 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6059]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4759], srcs := [PTX.Opnd.reg 1407, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 427) (by kernel_rfl)

theorem code_6060 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6060]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4760], srcs := [PTX.Opnd.reg 1408, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 428) (by kernel_rfl)

theorem code_6061 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6061]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8510],
          srcs := [PTX.Opnd.reg 4759, PTX.Opnd.reg 4760] } } :=
  codeSlice_at shardCode_ok (i := 429) (by kernel_rfl)

theorem code_6062 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6062]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4761],
          srcs := [PTX.Opnd.f32imm 1262485504] } } :=
  codeSlice_at shardCode_ok (i := 430) (by kernel_rfl)

theorem code_6063 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6063]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8511],
          srcs := [PTX.Opnd.reg 4761, PTX.Opnd.reg 4761] } } :=
  codeSlice_at shardCode_ok (i := 431) (by kernel_rfl)

theorem code_6064 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6064]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8512],
          srcs := [PTX.Opnd.reg 8510, PTX.Opnd.reg 8511] } } :=
  codeSlice_at shardCode_ok (i := 432) (by kernel_rfl)

theorem code_6065 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6065]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4669, some 4672], srcs := [PTX.Opnd.reg 8512] } } :=
  codeSlice_at shardCode_ok (i := 433) (by kernel_rfl)

theorem code_6066 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6066]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8513],
          srcs := [PTX.Opnd.reg 8512, PTX.Opnd.reg 8511] } } :=
  codeSlice_at shardCode_ok (i := 434) (by kernel_rfl)

theorem code_6067 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6067]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8514],
          srcs := [PTX.Opnd.reg 8510, PTX.Opnd.reg 8513] } } :=
  codeSlice_at shardCode_ok (i := 435) (by kernel_rfl)

theorem code_6068 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6068]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4762],
          srcs := [PTX.Opnd.f32imm 1047070372] } } :=
  codeSlice_at shardCode_ok (i := 436) (by kernel_rfl)

theorem code_6069 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6069]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8515],
          srcs := [PTX.Opnd.reg 4762, PTX.Opnd.reg 4762] } } :=
  codeSlice_at shardCode_ok (i := 437) (by kernel_rfl)

theorem code_6070 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6070]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4763],
          srcs := [PTX.Opnd.f32imm 1033760925] } } :=
  codeSlice_at shardCode_ok (i := 438) (by kernel_rfl)

theorem code_6071 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6071]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8516],
          srcs := [PTX.Opnd.reg 4763, PTX.Opnd.reg 4763] } } :=
  codeSlice_at shardCode_ok (i := 439) (by kernel_rfl)

theorem code_6072 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6072]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8517],
          srcs := [PTX.Opnd.reg 8516, PTX.Opnd.reg 8514, PTX.Opnd.reg 8515] } } :=
  codeSlice_at shardCode_ok (i := 440) (by kernel_rfl)

theorem code_6073 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6073]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4764],
          srcs := [PTX.Opnd.f32imm 1060238617] } } :=
  codeSlice_at shardCode_ok (i := 441) (by kernel_rfl)

theorem code_6074 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6074]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8518],
          srcs := [PTX.Opnd.reg 4764, PTX.Opnd.reg 4764] } } :=
  codeSlice_at shardCode_ok (i := 442) (by kernel_rfl)

theorem code_6075 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6075]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8519],
          srcs := [PTX.Opnd.reg 8517, PTX.Opnd.reg 8514, PTX.Opnd.reg 8518] } } :=
  codeSlice_at shardCode_ok (i := 443) (by kernel_rfl)

theorem code_6076 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6076]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4765],
          srcs := [PTX.Opnd.f32imm 1065353216] } } :=
  codeSlice_at shardCode_ok (i := 444) (by kernel_rfl)

theorem code_6077 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6077]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8520],
          srcs := [PTX.Opnd.reg 4765, PTX.Opnd.reg 4765] } } :=
  codeSlice_at shardCode_ok (i := 445) (by kernel_rfl)

theorem code_6078 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6078]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8521],
          srcs := [PTX.Opnd.reg 8519, PTX.Opnd.reg 8514, PTX.Opnd.reg 8520] } } :=
  codeSlice_at shardCode_ok (i := 446) (by kernel_rfl)

theorem code_6079 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6079]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4670, some 4673], srcs := [PTX.Opnd.reg 8521] } } :=
  codeSlice_at shardCode_ok (i := 447) (by kernel_rfl)

theorem code_6080 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6080]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9756],
          srcs := [PTX.Opnd.reg 4669] } } :=
  codeSlice_at shardCode_ok (i := 448) (by kernel_rfl)

theorem code_6081 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6081]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9757],
          srcs := [PTX.Opnd.reg 4670] } } :=
  codeSlice_at shardCode_ok (i := 449) (by kernel_rfl)

theorem code_6082 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6082]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9758], srcs := [PTX.Opnd.reg 9756, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 450) (by kernel_rfl)

theorem code_6083 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6083]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9759], srcs := [PTX.Opnd.reg 9758, PTX.Opnd.reg 9757] } } :=
  codeSlice_at shardCode_ok (i := 451) (by kernel_rfl)

theorem code_6084 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6084]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4668],
          srcs := [PTX.Opnd.reg 9759] } } :=
  codeSlice_at shardCode_ok (i := 452) (by kernel_rfl)

theorem code_6085 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6085]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9760],
          srcs := [PTX.Opnd.reg 4672] } } :=
  codeSlice_at shardCode_ok (i := 453) (by kernel_rfl)

theorem code_6086 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6086]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9761],
          srcs := [PTX.Opnd.reg 4673] } } :=
  codeSlice_at shardCode_ok (i := 454) (by kernel_rfl)

theorem code_6087 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6087]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9762], srcs := [PTX.Opnd.reg 9760, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 455) (by kernel_rfl)

theorem code_6088 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6088]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9763], srcs := [PTX.Opnd.reg 9762, PTX.Opnd.reg 9761] } } :=
  codeSlice_at shardCode_ok (i := 456) (by kernel_rfl)

theorem code_6089 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6089]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4671],
          srcs := [PTX.Opnd.reg 9763] } } :=
  codeSlice_at shardCode_ok (i := 457) (by kernel_rfl)

theorem code_6090 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6090]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9595],
          srcs := [PTX.Opnd.reg 4668, PTX.Opnd.reg 4671] } } :=
  codeSlice_at shardCode_ok (i := 458) (by kernel_rfl)

theorem code_6091 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6091]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4766], srcs := [PTX.Opnd.reg 1409, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 459) (by kernel_rfl)

theorem code_6092 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6092]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4767], srcs := [PTX.Opnd.reg 1410, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 460) (by kernel_rfl)

theorem code_6093 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6093]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8522],
          srcs := [PTX.Opnd.reg 4766, PTX.Opnd.reg 4767] } } :=
  codeSlice_at shardCode_ok (i := 461) (by kernel_rfl)

theorem code_6094 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6094]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8523],
          srcs := [PTX.Opnd.reg 8522, PTX.Opnd.reg 8511] } } :=
  codeSlice_at shardCode_ok (i := 462) (by kernel_rfl)

theorem code_6095 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6095]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4675, some 4678], srcs := [PTX.Opnd.reg 8523] } } :=
  codeSlice_at shardCode_ok (i := 463) (by kernel_rfl)

theorem code_6096 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6096]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8524],
          srcs := [PTX.Opnd.reg 8523, PTX.Opnd.reg 8511] } } :=
  codeSlice_at shardCode_ok (i := 464) (by kernel_rfl)

theorem code_6097 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6097]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8525],
          srcs := [PTX.Opnd.reg 8522, PTX.Opnd.reg 8524] } } :=
  codeSlice_at shardCode_ok (i := 465) (by kernel_rfl)

theorem code_6098 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6098]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8526],
          srcs := [PTX.Opnd.reg 8516, PTX.Opnd.reg 8525, PTX.Opnd.reg 8515] } } :=
  codeSlice_at shardCode_ok (i := 466) (by kernel_rfl)

theorem code_6099 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6099]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8527],
          srcs := [PTX.Opnd.reg 8526, PTX.Opnd.reg 8525, PTX.Opnd.reg 8518] } } :=
  codeSlice_at shardCode_ok (i := 467) (by kernel_rfl)

theorem code_6100 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6100]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8528],
          srcs := [PTX.Opnd.reg 8527, PTX.Opnd.reg 8525, PTX.Opnd.reg 8520] } } :=
  codeSlice_at shardCode_ok (i := 468) (by kernel_rfl)

theorem code_6101 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6101]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4676, some 4679], srcs := [PTX.Opnd.reg 8528] } } :=
  codeSlice_at shardCode_ok (i := 469) (by kernel_rfl)

theorem code_6102 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6102]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9764],
          srcs := [PTX.Opnd.reg 4675] } } :=
  codeSlice_at shardCode_ok (i := 470) (by kernel_rfl)

theorem code_6103 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6103]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9765],
          srcs := [PTX.Opnd.reg 4676] } } :=
  codeSlice_at shardCode_ok (i := 471) (by kernel_rfl)

theorem code_6104 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6104]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9766], srcs := [PTX.Opnd.reg 9764, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 472) (by kernel_rfl)

theorem code_6105 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6105]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9767], srcs := [PTX.Opnd.reg 9766, PTX.Opnd.reg 9765] } } :=
  codeSlice_at shardCode_ok (i := 473) (by kernel_rfl)

theorem code_6106 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6106]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4674],
          srcs := [PTX.Opnd.reg 9767] } } :=
  codeSlice_at shardCode_ok (i := 474) (by kernel_rfl)

theorem code_6107 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6107]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9768],
          srcs := [PTX.Opnd.reg 4678] } } :=
  codeSlice_at shardCode_ok (i := 475) (by kernel_rfl)

theorem code_6108 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6108]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9769],
          srcs := [PTX.Opnd.reg 4679] } } :=
  codeSlice_at shardCode_ok (i := 476) (by kernel_rfl)

theorem code_6109 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6109]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9770], srcs := [PTX.Opnd.reg 9768, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 477) (by kernel_rfl)

theorem code_6110 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6110]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9771], srcs := [PTX.Opnd.reg 9770, PTX.Opnd.reg 9769] } } :=
  codeSlice_at shardCode_ok (i := 478) (by kernel_rfl)

theorem code_6111 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6111]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4677],
          srcs := [PTX.Opnd.reg 9771] } } :=
  codeSlice_at shardCode_ok (i := 479) (by kernel_rfl)

theorem code_6112 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6112]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9596],
          srcs := [PTX.Opnd.reg 4674, PTX.Opnd.reg 4677] } } :=
  codeSlice_at shardCode_ok (i := 480) (by kernel_rfl)

theorem code_6113 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6113]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4768], srcs := [PTX.Opnd.reg 1411] } } :=
  codeSlice_at shardCode_ok (i := 481) (by kernel_rfl)

theorem code_6114 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6114]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4769], srcs := [PTX.Opnd.reg 1412] } } :=
  codeSlice_at shardCode_ok (i := 482) (by kernel_rfl)

theorem code_6115 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6115]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9597],
          srcs := [PTX.Opnd.reg 4768, PTX.Opnd.reg 4769] } } :=
  codeSlice_at shardCode_ok (i := 483) (by kernel_rfl)

theorem code_6116 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6116]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4770], srcs := [PTX.Opnd.reg 1413] } } :=
  codeSlice_at shardCode_ok (i := 484) (by kernel_rfl)

theorem code_6117 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6117]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4771], srcs := [PTX.Opnd.reg 1414] } } :=
  codeSlice_at shardCode_ok (i := 485) (by kernel_rfl)

theorem code_6118 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6118]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9598],
          srcs := [PTX.Opnd.reg 4770, PTX.Opnd.reg 4771] } } :=
  codeSlice_at shardCode_ok (i := 486) (by kernel_rfl)

theorem code_6119 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6119]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4772], srcs := [PTX.Opnd.reg 1415] } } :=
  codeSlice_at shardCode_ok (i := 487) (by kernel_rfl)

theorem code_6120 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6120]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4773], srcs := [PTX.Opnd.reg 1416] } } :=
  codeSlice_at shardCode_ok (i := 488) (by kernel_rfl)

theorem code_6121 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6121]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9599],
          srcs := [PTX.Opnd.reg 4772, PTX.Opnd.reg 4773] } } :=
  codeSlice_at shardCode_ok (i := 489) (by kernel_rfl)

theorem code_6122 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6122]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4774], srcs := [PTX.Opnd.reg 1417] } } :=
  codeSlice_at shardCode_ok (i := 490) (by kernel_rfl)

theorem code_6123 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6123]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4775], srcs := [PTX.Opnd.reg 1418] } } :=
  codeSlice_at shardCode_ok (i := 491) (by kernel_rfl)

theorem code_6124 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6124]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9600],
          srcs := [PTX.Opnd.reg 4774, PTX.Opnd.reg 4775] } } :=
  codeSlice_at shardCode_ok (i := 492) (by kernel_rfl)

theorem code_6125 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6125]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4776], srcs := [PTX.Opnd.reg 1419] } } :=
  codeSlice_at shardCode_ok (i := 493) (by kernel_rfl)

theorem code_6126 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6126]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4777], srcs := [PTX.Opnd.reg 1420] } } :=
  codeSlice_at shardCode_ok (i := 494) (by kernel_rfl)

theorem code_6127 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6127]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9601],
          srcs := [PTX.Opnd.reg 4776, PTX.Opnd.reg 4777] } } :=
  codeSlice_at shardCode_ok (i := 495) (by kernel_rfl)

theorem code_6128 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6128]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4778], srcs := [PTX.Opnd.reg 1421] } } :=
  codeSlice_at shardCode_ok (i := 496) (by kernel_rfl)

theorem code_6129 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6129]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4779], srcs := [PTX.Opnd.reg 1422] } } :=
  codeSlice_at shardCode_ok (i := 497) (by kernel_rfl)

theorem code_6130 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6130]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9602],
          srcs := [PTX.Opnd.reg 4778, PTX.Opnd.reg 4779] } } :=
  codeSlice_at shardCode_ok (i := 498) (by kernel_rfl)

theorem code_6131 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6131]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4780], srcs := [PTX.Opnd.reg 1423, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 499) (by kernel_rfl)

theorem code_6132 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6132]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4781], srcs := [PTX.Opnd.reg 1424, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 500) (by kernel_rfl)

theorem code_6133 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6133]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8529],
          srcs := [PTX.Opnd.reg 4780, PTX.Opnd.reg 4781] } } :=
  codeSlice_at shardCode_ok (i := 501) (by kernel_rfl)

theorem code_6134 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6134]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8530],
          srcs := [PTX.Opnd.reg 8529, PTX.Opnd.reg 8511] } } :=
  codeSlice_at shardCode_ok (i := 502) (by kernel_rfl)

theorem code_6135 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6135]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4681, some 4684], srcs := [PTX.Opnd.reg 8530] } } :=
  codeSlice_at shardCode_ok (i := 503) (by kernel_rfl)

theorem code_6136 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6136]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8531],
          srcs := [PTX.Opnd.reg 8530, PTX.Opnd.reg 8511] } } :=
  codeSlice_at shardCode_ok (i := 504) (by kernel_rfl)

theorem code_6137 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6137]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8532],
          srcs := [PTX.Opnd.reg 8529, PTX.Opnd.reg 8531] } } :=
  codeSlice_at shardCode_ok (i := 505) (by kernel_rfl)

theorem code_6138 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6138]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8533],
          srcs := [PTX.Opnd.reg 8516, PTX.Opnd.reg 8532, PTX.Opnd.reg 8515] } } :=
  codeSlice_at shardCode_ok (i := 506) (by kernel_rfl)

theorem code_6139 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6139]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8534],
          srcs := [PTX.Opnd.reg 8533, PTX.Opnd.reg 8532, PTX.Opnd.reg 8518] } } :=
  codeSlice_at shardCode_ok (i := 507) (by kernel_rfl)

theorem code_6140 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6140]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8535],
          srcs := [PTX.Opnd.reg 8534, PTX.Opnd.reg 8532, PTX.Opnd.reg 8520] } } :=
  codeSlice_at shardCode_ok (i := 508) (by kernel_rfl)

theorem code_6141 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6141]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4682, some 4685], srcs := [PTX.Opnd.reg 8535] } } :=
  codeSlice_at shardCode_ok (i := 509) (by kernel_rfl)

theorem code_6142 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6142]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9772],
          srcs := [PTX.Opnd.reg 4681] } } :=
  codeSlice_at shardCode_ok (i := 510) (by kernel_rfl)

theorem code_6143 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6143]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9773],
          srcs := [PTX.Opnd.reg 4682] } } :=
  codeSlice_at shardCode_ok (i := 511) (by kernel_rfl)

end PTX.Kernels.TmlFa4Fwd.Flow

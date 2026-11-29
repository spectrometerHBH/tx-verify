-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Cert.Shard9

@[expose] public section

set_option linter.style.longLine false

namespace PTX.Kernels.TmlFa4Fwd.Flow
open PTX PTX.V5.Cert PTX.Kernels.TmlFa4Fwd.Proof.Shard9

theorem code_4608 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4608]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1245], srcs := [PTX.Opnd.reg 3701] } } :=
  codeSlice_at shardCode_ok (i := 0) rfl

theorem code_4609 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4609]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1246], srcs := [PTX.Opnd.reg 3702] } } :=
  codeSlice_at shardCode_ok (i := 1) rfl

theorem code_4610 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4610]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1247], srcs := [PTX.Opnd.reg 3703] } } :=
  codeSlice_at shardCode_ok (i := 2) rfl

theorem code_4611 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4611]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1248], srcs := [PTX.Opnd.reg 3704] } } :=
  codeSlice_at shardCode_ok (i := 3) rfl

theorem code_4612 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4612]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1249], srcs := [PTX.Opnd.reg 3705] } } :=
  codeSlice_at shardCode_ok (i := 4) rfl

theorem code_4613 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4613]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1250], srcs := [PTX.Opnd.reg 3706] } } :=
  codeSlice_at shardCode_ok (i := 5) rfl

theorem code_4614 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4614]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1251], srcs := [PTX.Opnd.reg 3707] } } :=
  codeSlice_at shardCode_ok (i := 6) rfl

theorem code_4615 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4615]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1252], srcs := [PTX.Opnd.reg 3708] } } :=
  codeSlice_at shardCode_ok (i := 7) rfl

theorem code_4616 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4616]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1253], srcs := [PTX.Opnd.reg 3709] } } :=
  codeSlice_at shardCode_ok (i := 8) rfl

theorem code_4617 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4617]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1254], srcs := [PTX.Opnd.reg 3710] } } :=
  codeSlice_at shardCode_ok (i := 9) rfl

theorem code_4618 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4618]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1255], srcs := [PTX.Opnd.reg 3711] } } :=
  codeSlice_at shardCode_ok (i := 10) rfl

theorem code_4619 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4619]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1256], srcs := [PTX.Opnd.reg 3712] } } :=
  codeSlice_at shardCode_ok (i := 11) rfl

theorem code_4620 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4620]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1257], srcs := [PTX.Opnd.reg 3713] } } :=
  codeSlice_at shardCode_ok (i := 12) rfl

theorem code_4621 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4621]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1258], srcs := [PTX.Opnd.reg 3714] } } :=
  codeSlice_at shardCode_ok (i := 13) rfl

theorem code_4622 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4622]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1259], srcs := [PTX.Opnd.reg 3715] } } :=
  codeSlice_at shardCode_ok (i := 14) rfl

theorem code_4623 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4623]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1260], srcs := [PTX.Opnd.reg 3716] } } :=
  codeSlice_at shardCode_ok (i := 15) rfl

theorem code_4624 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4624]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1261], srcs := [PTX.Opnd.reg 3717] } } :=
  codeSlice_at shardCode_ok (i := 16) rfl

theorem code_4625 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4625]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1262], srcs := [PTX.Opnd.reg 3718] } } :=
  codeSlice_at shardCode_ok (i := 17) rfl

theorem code_4626 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4626]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3815, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1234, PTX.Opnd.reg 1233] } } :=
  codeSlice_at shardCode_ok (i := 18) rfl

theorem code_4627 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4627]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3816, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1232, PTX.Opnd.reg 1231] } } :=
  codeSlice_at shardCode_ok (i := 19) rfl

theorem code_4628 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4628]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8154],
          srcs := [PTX.Opnd.reg 3816, PTX.Opnd.reg 3815] } } :=
  codeSlice_at shardCode_ok (i := 20) rfl

theorem code_4629 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4629]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3817, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1238, PTX.Opnd.reg 1237] } } :=
  codeSlice_at shardCode_ok (i := 21) rfl

theorem code_4630 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4630]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3818, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1236, PTX.Opnd.reg 1235] } } :=
  codeSlice_at shardCode_ok (i := 22) rfl

theorem code_4631 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4631]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8155],
          srcs := [PTX.Opnd.reg 3818, PTX.Opnd.reg 3817] } } :=
  codeSlice_at shardCode_ok (i := 23) rfl

theorem code_4632 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4632]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3819, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1242, PTX.Opnd.reg 1241] } } :=
  codeSlice_at shardCode_ok (i := 24) rfl

theorem code_4633 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4633]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3820, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1240, PTX.Opnd.reg 1239] } } :=
  codeSlice_at shardCode_ok (i := 25) rfl

theorem code_4634 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4634]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8156],
          srcs := [PTX.Opnd.reg 3820, PTX.Opnd.reg 3819] } } :=
  codeSlice_at shardCode_ok (i := 26) rfl

theorem code_4635 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4635]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3821, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1246, PTX.Opnd.reg 1245] } } :=
  codeSlice_at shardCode_ok (i := 27) rfl

theorem code_4636 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4636]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3822, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1244, PTX.Opnd.reg 1243] } } :=
  codeSlice_at shardCode_ok (i := 28) rfl

theorem code_4637 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4637]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8157],
          srcs := [PTX.Opnd.reg 3822, PTX.Opnd.reg 3821] } } :=
  codeSlice_at shardCode_ok (i := 29) rfl

theorem code_4638 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4638]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3823, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1250, PTX.Opnd.reg 1249] } } :=
  codeSlice_at shardCode_ok (i := 30) rfl

theorem code_4639 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4639]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3824, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1248, PTX.Opnd.reg 1247] } } :=
  codeSlice_at shardCode_ok (i := 31) rfl

theorem code_4640 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4640]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8158],
          srcs := [PTX.Opnd.reg 3824, PTX.Opnd.reg 3823] } } :=
  codeSlice_at shardCode_ok (i := 32) rfl

theorem code_4641 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4641]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3825, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1254, PTX.Opnd.reg 1253] } } :=
  codeSlice_at shardCode_ok (i := 33) rfl

theorem code_4642 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4642]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3826, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1252, PTX.Opnd.reg 1251] } } :=
  codeSlice_at shardCode_ok (i := 34) rfl

theorem code_4643 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4643]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8159],
          srcs := [PTX.Opnd.reg 3826, PTX.Opnd.reg 3825] } } :=
  codeSlice_at shardCode_ok (i := 35) rfl

theorem code_4644 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4644]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3827, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1258, PTX.Opnd.reg 1257] } } :=
  codeSlice_at shardCode_ok (i := 36) rfl

theorem code_4645 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4645]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3828, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1256, PTX.Opnd.reg 1255] } } :=
  codeSlice_at shardCode_ok (i := 37) rfl

theorem code_4646 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4646]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8160],
          srcs := [PTX.Opnd.reg 3828, PTX.Opnd.reg 3827] } } :=
  codeSlice_at shardCode_ok (i := 38) rfl

theorem code_4647 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4647]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3829, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1262, PTX.Opnd.reg 1261] } } :=
  codeSlice_at shardCode_ok (i := 39) rfl

theorem code_4648 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4648]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3830, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1260, PTX.Opnd.reg 1259] } } :=
  codeSlice_at shardCode_ok (i := 40) rfl

theorem code_4649 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4649]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8161],
          srcs := [PTX.Opnd.reg 3830, PTX.Opnd.reg 3829] } } :=
  codeSlice_at shardCode_ok (i := 41) rfl

theorem code_4650 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4650]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1263], srcs := [PTX.Opnd.reg 3719] } } :=
  codeSlice_at shardCode_ok (i := 42) rfl

theorem code_4651 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4651]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1264], srcs := [PTX.Opnd.reg 3720] } } :=
  codeSlice_at shardCode_ok (i := 43) rfl

theorem code_4652 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4652]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1265], srcs := [PTX.Opnd.reg 3721] } } :=
  codeSlice_at shardCode_ok (i := 44) rfl

theorem code_4653 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4653]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1266], srcs := [PTX.Opnd.reg 3722] } } :=
  codeSlice_at shardCode_ok (i := 45) rfl

theorem code_4654 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4654]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1267], srcs := [PTX.Opnd.reg 3723] } } :=
  codeSlice_at shardCode_ok (i := 46) rfl

theorem code_4655 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4655]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1268], srcs := [PTX.Opnd.reg 3724] } } :=
  codeSlice_at shardCode_ok (i := 47) rfl

theorem code_4656 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4656]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1269], srcs := [PTX.Opnd.reg 3725] } } :=
  codeSlice_at shardCode_ok (i := 48) rfl

theorem code_4657 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4657]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1270], srcs := [PTX.Opnd.reg 3726] } } :=
  codeSlice_at shardCode_ok (i := 49) rfl

theorem code_4658 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4658]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1271], srcs := [PTX.Opnd.reg 3727] } } :=
  codeSlice_at shardCode_ok (i := 50) rfl

theorem code_4659 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4659]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1272], srcs := [PTX.Opnd.reg 3728] } } :=
  codeSlice_at shardCode_ok (i := 51) rfl

theorem code_4660 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4660]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1273], srcs := [PTX.Opnd.reg 3729] } } :=
  codeSlice_at shardCode_ok (i := 52) rfl

theorem code_4661 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4661]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1274], srcs := [PTX.Opnd.reg 3730] } } :=
  codeSlice_at shardCode_ok (i := 53) rfl

theorem code_4662 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4662]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1275], srcs := [PTX.Opnd.reg 3731] } } :=
  codeSlice_at shardCode_ok (i := 54) rfl

theorem code_4663 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4663]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1276], srcs := [PTX.Opnd.reg 3732] } } :=
  codeSlice_at shardCode_ok (i := 55) rfl

theorem code_4664 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4664]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1277], srcs := [PTX.Opnd.reg 3733] } } :=
  codeSlice_at shardCode_ok (i := 56) rfl

theorem code_4665 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4665]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1278], srcs := [PTX.Opnd.reg 3734] } } :=
  codeSlice_at shardCode_ok (i := 57) rfl

theorem code_4666 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4666]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1279], srcs := [PTX.Opnd.reg 3735] } } :=
  codeSlice_at shardCode_ok (i := 58) rfl

theorem code_4667 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4667]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1280], srcs := [PTX.Opnd.reg 3736] } } :=
  codeSlice_at shardCode_ok (i := 59) rfl

theorem code_4668 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4668]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1281], srcs := [PTX.Opnd.reg 3737] } } :=
  codeSlice_at shardCode_ok (i := 60) rfl

theorem code_4669 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4669]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1282], srcs := [PTX.Opnd.reg 3738] } } :=
  codeSlice_at shardCode_ok (i := 61) rfl

theorem code_4670 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4670]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1283], srcs := [PTX.Opnd.reg 3739] } } :=
  codeSlice_at shardCode_ok (i := 62) rfl

theorem code_4671 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4671]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1284], srcs := [PTX.Opnd.reg 3740] } } :=
  codeSlice_at shardCode_ok (i := 63) rfl

theorem code_4672 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4672]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1285], srcs := [PTX.Opnd.reg 3741] } } :=
  codeSlice_at shardCode_ok (i := 64) rfl

theorem code_4673 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4673]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1286], srcs := [PTX.Opnd.reg 3742] } } :=
  codeSlice_at shardCode_ok (i := 65) rfl

theorem code_4674 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4674]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1287], srcs := [PTX.Opnd.reg 3743] } } :=
  codeSlice_at shardCode_ok (i := 66) rfl

theorem code_4675 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4675]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1288], srcs := [PTX.Opnd.reg 3744] } } :=
  codeSlice_at shardCode_ok (i := 67) rfl

theorem code_4676 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4676]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1289], srcs := [PTX.Opnd.reg 3745] } } :=
  codeSlice_at shardCode_ok (i := 68) rfl

theorem code_4677 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4677]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1290], srcs := [PTX.Opnd.reg 3746] } } :=
  codeSlice_at shardCode_ok (i := 69) rfl

theorem code_4678 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4678]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1291], srcs := [PTX.Opnd.reg 3747] } } :=
  codeSlice_at shardCode_ok (i := 70) rfl

theorem code_4679 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4679]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1292], srcs := [PTX.Opnd.reg 3748] } } :=
  codeSlice_at shardCode_ok (i := 71) rfl

theorem code_4680 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4680]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1293], srcs := [PTX.Opnd.reg 3749] } } :=
  codeSlice_at shardCode_ok (i := 72) rfl

theorem code_4681 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4681]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1294], srcs := [PTX.Opnd.reg 3750] } } :=
  codeSlice_at shardCode_ok (i := 73) rfl

theorem code_4682 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4682]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3831, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1266, PTX.Opnd.reg 1265] } } :=
  codeSlice_at shardCode_ok (i := 74) rfl

theorem code_4683 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4683]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3832, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1264, PTX.Opnd.reg 1263] } } :=
  codeSlice_at shardCode_ok (i := 75) rfl

theorem code_4684 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4684]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8162],
          srcs := [PTX.Opnd.reg 3832, PTX.Opnd.reg 3831] } } :=
  codeSlice_at shardCode_ok (i := 76) rfl

theorem code_4685 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4685]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3833, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1270, PTX.Opnd.reg 1269] } } :=
  codeSlice_at shardCode_ok (i := 77) rfl

theorem code_4686 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4686]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3834, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1268, PTX.Opnd.reg 1267] } } :=
  codeSlice_at shardCode_ok (i := 78) rfl

theorem code_4687 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4687]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8163],
          srcs := [PTX.Opnd.reg 3834, PTX.Opnd.reg 3833] } } :=
  codeSlice_at shardCode_ok (i := 79) rfl

theorem code_4688 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4688]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3835, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1274, PTX.Opnd.reg 1273] } } :=
  codeSlice_at shardCode_ok (i := 80) rfl

theorem code_4689 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4689]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3836, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1272, PTX.Opnd.reg 1271] } } :=
  codeSlice_at shardCode_ok (i := 81) rfl

theorem code_4690 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4690]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8164],
          srcs := [PTX.Opnd.reg 3836, PTX.Opnd.reg 3835] } } :=
  codeSlice_at shardCode_ok (i := 82) rfl

theorem code_4691 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4691]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3837, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1278, PTX.Opnd.reg 1277] } } :=
  codeSlice_at shardCode_ok (i := 83) rfl

theorem code_4692 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4692]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3838, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1276, PTX.Opnd.reg 1275] } } :=
  codeSlice_at shardCode_ok (i := 84) rfl

theorem code_4693 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4693]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8165],
          srcs := [PTX.Opnd.reg 3838, PTX.Opnd.reg 3837] } } :=
  codeSlice_at shardCode_ok (i := 85) rfl

theorem code_4694 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4694]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3839, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1282, PTX.Opnd.reg 1281] } } :=
  codeSlice_at shardCode_ok (i := 86) rfl

theorem code_4695 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4695]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3840, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1280, PTX.Opnd.reg 1279] } } :=
  codeSlice_at shardCode_ok (i := 87) rfl

theorem code_4696 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4696]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8166],
          srcs := [PTX.Opnd.reg 3840, PTX.Opnd.reg 3839] } } :=
  codeSlice_at shardCode_ok (i := 88) rfl

theorem code_4697 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4697]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3841, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1286, PTX.Opnd.reg 1285] } } :=
  codeSlice_at shardCode_ok (i := 89) rfl

theorem code_4698 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4698]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3842, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1284, PTX.Opnd.reg 1283] } } :=
  codeSlice_at shardCode_ok (i := 90) rfl

theorem code_4699 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4699]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8167],
          srcs := [PTX.Opnd.reg 3842, PTX.Opnd.reg 3841] } } :=
  codeSlice_at shardCode_ok (i := 91) rfl

theorem code_4700 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4700]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3843, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1290, PTX.Opnd.reg 1289] } } :=
  codeSlice_at shardCode_ok (i := 92) rfl

theorem code_4701 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4701]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3844, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1288, PTX.Opnd.reg 1287] } } :=
  codeSlice_at shardCode_ok (i := 93) rfl

theorem code_4702 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4702]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8168],
          srcs := [PTX.Opnd.reg 3844, PTX.Opnd.reg 3843] } } :=
  codeSlice_at shardCode_ok (i := 94) rfl

theorem code_4703 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4703]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3845, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1294, PTX.Opnd.reg 1293] } } :=
  codeSlice_at shardCode_ok (i := 95) rfl

theorem code_4704 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4704]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3846, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1292, PTX.Opnd.reg 1291] } } :=
  codeSlice_at shardCode_ok (i := 96) rfl

theorem code_4705 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4705]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8169],
          srcs := [PTX.Opnd.reg 3846, PTX.Opnd.reg 3845] } } :=
  codeSlice_at shardCode_ok (i := 97) rfl

theorem code_4706 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4706]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1295], srcs := [PTX.Opnd.reg 3751] } } :=
  codeSlice_at shardCode_ok (i := 98) rfl

theorem code_4707 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4707]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1296], srcs := [PTX.Opnd.reg 3752] } } :=
  codeSlice_at shardCode_ok (i := 99) rfl

theorem code_4708 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4708]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1297], srcs := [PTX.Opnd.reg 3753] } } :=
  codeSlice_at shardCode_ok (i := 100) rfl

theorem code_4709 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4709]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1298], srcs := [PTX.Opnd.reg 3754] } } :=
  codeSlice_at shardCode_ok (i := 101) rfl

theorem code_4710 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4710]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1299], srcs := [PTX.Opnd.reg 3755] } } :=
  codeSlice_at shardCode_ok (i := 102) rfl

theorem code_4711 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4711]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1300], srcs := [PTX.Opnd.reg 3756] } } :=
  codeSlice_at shardCode_ok (i := 103) rfl

theorem code_4712 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4712]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1301], srcs := [PTX.Opnd.reg 3757] } } :=
  codeSlice_at shardCode_ok (i := 104) rfl

theorem code_4713 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4713]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1302], srcs := [PTX.Opnd.reg 3758] } } :=
  codeSlice_at shardCode_ok (i := 105) rfl

theorem code_4714 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4714]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1303], srcs := [PTX.Opnd.reg 3759] } } :=
  codeSlice_at shardCode_ok (i := 106) rfl

theorem code_4715 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4715]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1304], srcs := [PTX.Opnd.reg 3760] } } :=
  codeSlice_at shardCode_ok (i := 107) rfl

theorem code_4716 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4716]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1305], srcs := [PTX.Opnd.reg 3761] } } :=
  codeSlice_at shardCode_ok (i := 108) rfl

theorem code_4717 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4717]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1306], srcs := [PTX.Opnd.reg 3762] } } :=
  codeSlice_at shardCode_ok (i := 109) rfl

theorem code_4718 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4718]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1307], srcs := [PTX.Opnd.reg 3763] } } :=
  codeSlice_at shardCode_ok (i := 110) rfl

theorem code_4719 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4719]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1308], srcs := [PTX.Opnd.reg 3764] } } :=
  codeSlice_at shardCode_ok (i := 111) rfl

theorem code_4720 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4720]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1309], srcs := [PTX.Opnd.reg 3765] } } :=
  codeSlice_at shardCode_ok (i := 112) rfl

theorem code_4721 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4721]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1310], srcs := [PTX.Opnd.reg 3766] } } :=
  codeSlice_at shardCode_ok (i := 113) rfl

theorem code_4722 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4722]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1311], srcs := [PTX.Opnd.reg 3767] } } :=
  codeSlice_at shardCode_ok (i := 114) rfl

theorem code_4723 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4723]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1312], srcs := [PTX.Opnd.reg 3768] } } :=
  codeSlice_at shardCode_ok (i := 115) rfl

theorem code_4724 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4724]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1313], srcs := [PTX.Opnd.reg 3769] } } :=
  codeSlice_at shardCode_ok (i := 116) rfl

theorem code_4725 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4725]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1314], srcs := [PTX.Opnd.reg 3770] } } :=
  codeSlice_at shardCode_ok (i := 117) rfl

theorem code_4726 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4726]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1315], srcs := [PTX.Opnd.reg 3771] } } :=
  codeSlice_at shardCode_ok (i := 118) rfl

theorem code_4727 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4727]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1316], srcs := [PTX.Opnd.reg 3772] } } :=
  codeSlice_at shardCode_ok (i := 119) rfl

theorem code_4728 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4728]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1317], srcs := [PTX.Opnd.reg 3773] } } :=
  codeSlice_at shardCode_ok (i := 120) rfl

theorem code_4729 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4729]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1318], srcs := [PTX.Opnd.reg 3774] } } :=
  codeSlice_at shardCode_ok (i := 121) rfl

theorem code_4730 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4730]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1319], srcs := [PTX.Opnd.reg 3775] } } :=
  codeSlice_at shardCode_ok (i := 122) rfl

theorem code_4731 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4731]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1320], srcs := [PTX.Opnd.reg 3776] } } :=
  codeSlice_at shardCode_ok (i := 123) rfl

theorem code_4732 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4732]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1321], srcs := [PTX.Opnd.reg 3777] } } :=
  codeSlice_at shardCode_ok (i := 124) rfl

theorem code_4733 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4733]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1322], srcs := [PTX.Opnd.reg 3778] } } :=
  codeSlice_at shardCode_ok (i := 125) rfl

theorem code_4734 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4734]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1323], srcs := [PTX.Opnd.reg 3779] } } :=
  codeSlice_at shardCode_ok (i := 126) rfl

theorem code_4735 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4735]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1324], srcs := [PTX.Opnd.reg 3780] } } :=
  codeSlice_at shardCode_ok (i := 127) rfl

theorem code_4736 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4736]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1325], srcs := [PTX.Opnd.reg 3781] } } :=
  codeSlice_at shardCode_ok (i := 128) rfl

theorem code_4737 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4737]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1326], srcs := [PTX.Opnd.reg 3782] } } :=
  codeSlice_at shardCode_ok (i := 129) rfl

theorem code_4738 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4738]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3847, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1298, PTX.Opnd.reg 1297] } } :=
  codeSlice_at shardCode_ok (i := 130) rfl

theorem code_4739 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4739]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3848, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1296, PTX.Opnd.reg 1295] } } :=
  codeSlice_at shardCode_ok (i := 131) rfl

theorem code_4740 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4740]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8170],
          srcs := [PTX.Opnd.reg 3848, PTX.Opnd.reg 3847] } } :=
  codeSlice_at shardCode_ok (i := 132) rfl

theorem code_4741 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4741]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3849, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1302, PTX.Opnd.reg 1301] } } :=
  codeSlice_at shardCode_ok (i := 133) rfl

theorem code_4742 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4742]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3850, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1300, PTX.Opnd.reg 1299] } } :=
  codeSlice_at shardCode_ok (i := 134) rfl

theorem code_4743 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4743]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8171],
          srcs := [PTX.Opnd.reg 3850, PTX.Opnd.reg 3849] } } :=
  codeSlice_at shardCode_ok (i := 135) rfl

theorem code_4744 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4744]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3851, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1306, PTX.Opnd.reg 1305] } } :=
  codeSlice_at shardCode_ok (i := 136) rfl

theorem code_4745 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4745]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3852, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1304, PTX.Opnd.reg 1303] } } :=
  codeSlice_at shardCode_ok (i := 137) rfl

theorem code_4746 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4746]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8172],
          srcs := [PTX.Opnd.reg 3852, PTX.Opnd.reg 3851] } } :=
  codeSlice_at shardCode_ok (i := 138) rfl

theorem code_4747 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4747]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3853, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1310, PTX.Opnd.reg 1309] } } :=
  codeSlice_at shardCode_ok (i := 139) rfl

theorem code_4748 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4748]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3854, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1308, PTX.Opnd.reg 1307] } } :=
  codeSlice_at shardCode_ok (i := 140) rfl

theorem code_4749 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4749]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8173],
          srcs := [PTX.Opnd.reg 3854, PTX.Opnd.reg 3853] } } :=
  codeSlice_at shardCode_ok (i := 141) rfl

theorem code_4750 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4750]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3855, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1314, PTX.Opnd.reg 1313] } } :=
  codeSlice_at shardCode_ok (i := 142) rfl

theorem code_4751 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4751]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3856, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1312, PTX.Opnd.reg 1311] } } :=
  codeSlice_at shardCode_ok (i := 143) rfl

theorem code_4752 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4752]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8174],
          srcs := [PTX.Opnd.reg 3856, PTX.Opnd.reg 3855] } } :=
  codeSlice_at shardCode_ok (i := 144) rfl

theorem code_4753 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4753]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3857, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1318, PTX.Opnd.reg 1317] } } :=
  codeSlice_at shardCode_ok (i := 145) rfl

theorem code_4754 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4754]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3858, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1316, PTX.Opnd.reg 1315] } } :=
  codeSlice_at shardCode_ok (i := 146) rfl

theorem code_4755 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4755]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8175],
          srcs := [PTX.Opnd.reg 3858, PTX.Opnd.reg 3857] } } :=
  codeSlice_at shardCode_ok (i := 147) rfl

theorem code_4756 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4756]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3859, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1322, PTX.Opnd.reg 1321] } } :=
  codeSlice_at shardCode_ok (i := 148) rfl

theorem code_4757 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4757]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3860, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1320, PTX.Opnd.reg 1319] } } :=
  codeSlice_at shardCode_ok (i := 149) rfl

theorem code_4758 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4758]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8176],
          srcs := [PTX.Opnd.reg 3860, PTX.Opnd.reg 3859] } } :=
  codeSlice_at shardCode_ok (i := 150) rfl

theorem code_4759 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4759]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3861, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1326, PTX.Opnd.reg 1325] } } :=
  codeSlice_at shardCode_ok (i := 151) rfl

theorem code_4760 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4760]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3862, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1324, PTX.Opnd.reg 1323] } } :=
  codeSlice_at shardCode_ok (i := 152) rfl

theorem code_4761 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4761]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8177],
          srcs := [PTX.Opnd.reg 3862, PTX.Opnd.reg 3861] } } :=
  codeSlice_at shardCode_ok (i := 153) rfl

theorem code_4762 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4762]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1327], srcs := [PTX.Opnd.reg 3783] } } :=
  codeSlice_at shardCode_ok (i := 154) rfl

theorem code_4763 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4763]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1328], srcs := [PTX.Opnd.reg 3784] } } :=
  codeSlice_at shardCode_ok (i := 155) rfl

theorem code_4764 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4764]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1329], srcs := [PTX.Opnd.reg 3785] } } :=
  codeSlice_at shardCode_ok (i := 156) rfl

theorem code_4765 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4765]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1330], srcs := [PTX.Opnd.reg 3786] } } :=
  codeSlice_at shardCode_ok (i := 157) rfl

theorem code_4766 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4766]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1331], srcs := [PTX.Opnd.reg 3787] } } :=
  codeSlice_at shardCode_ok (i := 158) rfl

theorem code_4767 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4767]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1332], srcs := [PTX.Opnd.reg 3788] } } :=
  codeSlice_at shardCode_ok (i := 159) rfl

theorem code_4768 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4768]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1333], srcs := [PTX.Opnd.reg 3789] } } :=
  codeSlice_at shardCode_ok (i := 160) rfl

theorem code_4769 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4769]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1334], srcs := [PTX.Opnd.reg 3790] } } :=
  codeSlice_at shardCode_ok (i := 161) rfl

theorem code_4770 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4770]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1335], srcs := [PTX.Opnd.reg 3791] } } :=
  codeSlice_at shardCode_ok (i := 162) rfl

theorem code_4771 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4771]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1336], srcs := [PTX.Opnd.reg 3792] } } :=
  codeSlice_at shardCode_ok (i := 163) rfl

theorem code_4772 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4772]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1337], srcs := [PTX.Opnd.reg 3793] } } :=
  codeSlice_at shardCode_ok (i := 164) rfl

theorem code_4773 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4773]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1338], srcs := [PTX.Opnd.reg 3794] } } :=
  codeSlice_at shardCode_ok (i := 165) rfl

theorem code_4774 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4774]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1339], srcs := [PTX.Opnd.reg 3795] } } :=
  codeSlice_at shardCode_ok (i := 166) rfl

theorem code_4775 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4775]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1340], srcs := [PTX.Opnd.reg 3796] } } :=
  codeSlice_at shardCode_ok (i := 167) rfl

theorem code_4776 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4776]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1341], srcs := [PTX.Opnd.reg 3797] } } :=
  codeSlice_at shardCode_ok (i := 168) rfl

theorem code_4777 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4777]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1342], srcs := [PTX.Opnd.reg 3798] } } :=
  codeSlice_at shardCode_ok (i := 169) rfl

theorem code_4778 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4778]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1343], srcs := [PTX.Opnd.reg 3799] } } :=
  codeSlice_at shardCode_ok (i := 170) rfl

theorem code_4779 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4779]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1344], srcs := [PTX.Opnd.reg 3800] } } :=
  codeSlice_at shardCode_ok (i := 171) rfl

theorem code_4780 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4780]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1345], srcs := [PTX.Opnd.reg 3801] } } :=
  codeSlice_at shardCode_ok (i := 172) rfl

theorem code_4781 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4781]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1346], srcs := [PTX.Opnd.reg 3802] } } :=
  codeSlice_at shardCode_ok (i := 173) rfl

theorem code_4782 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4782]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1347], srcs := [PTX.Opnd.reg 3803] } } :=
  codeSlice_at shardCode_ok (i := 174) rfl

theorem code_4783 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4783]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1348], srcs := [PTX.Opnd.reg 3804] } } :=
  codeSlice_at shardCode_ok (i := 175) rfl

theorem code_4784 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4784]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1349], srcs := [PTX.Opnd.reg 3805] } } :=
  codeSlice_at shardCode_ok (i := 176) rfl

theorem code_4785 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4785]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1350], srcs := [PTX.Opnd.reg 3806] } } :=
  codeSlice_at shardCode_ok (i := 177) rfl

theorem code_4786 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4786]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1351], srcs := [PTX.Opnd.reg 3807] } } :=
  codeSlice_at shardCode_ok (i := 178) rfl

theorem code_4787 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4787]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1352], srcs := [PTX.Opnd.reg 3808] } } :=
  codeSlice_at shardCode_ok (i := 179) rfl

theorem code_4788 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4788]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1353], srcs := [PTX.Opnd.reg 3809] } } :=
  codeSlice_at shardCode_ok (i := 180) rfl

theorem code_4789 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4789]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1354], srcs := [PTX.Opnd.reg 3810] } } :=
  codeSlice_at shardCode_ok (i := 181) rfl

theorem code_4790 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4790]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1355], srcs := [PTX.Opnd.reg 3811] } } :=
  codeSlice_at shardCode_ok (i := 182) rfl

theorem code_4791 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4791]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1356], srcs := [PTX.Opnd.reg 3812] } } :=
  codeSlice_at shardCode_ok (i := 183) rfl

theorem code_4792 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4792]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1357], srcs := [PTX.Opnd.reg 3813] } } :=
  codeSlice_at shardCode_ok (i := 184) rfl

theorem code_4793 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4793]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1358], srcs := [PTX.Opnd.reg 3814] } } :=
  codeSlice_at shardCode_ok (i := 185) rfl

theorem code_4794 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4794]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3863, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1330, PTX.Opnd.reg 1329] } } :=
  codeSlice_at shardCode_ok (i := 186) rfl

theorem code_4795 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4795]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3864, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1328, PTX.Opnd.reg 1327] } } :=
  codeSlice_at shardCode_ok (i := 187) rfl

theorem code_4796 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4796]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8178],
          srcs := [PTX.Opnd.reg 3864, PTX.Opnd.reg 3863] } } :=
  codeSlice_at shardCode_ok (i := 188) rfl

theorem code_4797 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4797]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3865, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1334, PTX.Opnd.reg 1333] } } :=
  codeSlice_at shardCode_ok (i := 189) rfl

theorem code_4798 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4798]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3866, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1332, PTX.Opnd.reg 1331] } } :=
  codeSlice_at shardCode_ok (i := 190) rfl

theorem code_4799 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4799]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8179],
          srcs := [PTX.Opnd.reg 3866, PTX.Opnd.reg 3865] } } :=
  codeSlice_at shardCode_ok (i := 191) rfl

theorem code_4800 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4800]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3867, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1338, PTX.Opnd.reg 1337] } } :=
  codeSlice_at shardCode_ok (i := 192) rfl

theorem code_4801 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4801]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3868, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1336, PTX.Opnd.reg 1335] } } :=
  codeSlice_at shardCode_ok (i := 193) rfl

theorem code_4802 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4802]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8180],
          srcs := [PTX.Opnd.reg 3868, PTX.Opnd.reg 3867] } } :=
  codeSlice_at shardCode_ok (i := 194) rfl

theorem code_4803 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4803]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3869, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1342, PTX.Opnd.reg 1341] } } :=
  codeSlice_at shardCode_ok (i := 195) rfl

theorem code_4804 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4804]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3870, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1340, PTX.Opnd.reg 1339] } } :=
  codeSlice_at shardCode_ok (i := 196) rfl

theorem code_4805 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4805]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8181],
          srcs := [PTX.Opnd.reg 3870, PTX.Opnd.reg 3869] } } :=
  codeSlice_at shardCode_ok (i := 197) rfl

theorem code_4806 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4806]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3871, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1346, PTX.Opnd.reg 1345] } } :=
  codeSlice_at shardCode_ok (i := 198) rfl

theorem code_4807 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4807]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3872, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1344, PTX.Opnd.reg 1343] } } :=
  codeSlice_at shardCode_ok (i := 199) rfl

theorem code_4808 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4808]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8182],
          srcs := [PTX.Opnd.reg 3872, PTX.Opnd.reg 3871] } } :=
  codeSlice_at shardCode_ok (i := 200) rfl

theorem code_4809 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4809]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3873, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1350, PTX.Opnd.reg 1349] } } :=
  codeSlice_at shardCode_ok (i := 201) rfl

theorem code_4810 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4810]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3874, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1348, PTX.Opnd.reg 1347] } } :=
  codeSlice_at shardCode_ok (i := 202) rfl

theorem code_4811 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4811]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8183],
          srcs := [PTX.Opnd.reg 3874, PTX.Opnd.reg 3873] } } :=
  codeSlice_at shardCode_ok (i := 203) rfl

theorem code_4812 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4812]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3875, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1354, PTX.Opnd.reg 1353] } } :=
  codeSlice_at shardCode_ok (i := 204) rfl

theorem code_4813 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4813]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3876, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1352, PTX.Opnd.reg 1351] } } :=
  codeSlice_at shardCode_ok (i := 205) rfl

theorem code_4814 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4814]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8184],
          srcs := [PTX.Opnd.reg 3876, PTX.Opnd.reg 3875] } } :=
  codeSlice_at shardCode_ok (i := 206) rfl

theorem code_4815 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4815]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3877, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1358, PTX.Opnd.reg 1357] } } :=
  codeSlice_at shardCode_ok (i := 207) rfl

theorem code_4816 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4816]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 3878, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1356, PTX.Opnd.reg 1355] } } :=
  codeSlice_at shardCode_ok (i := 208) rfl

theorem code_4817 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4817]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8185],
          srcs := [PTX.Opnd.reg 3878, PTX.Opnd.reg 3877] } } :=
  codeSlice_at shardCode_ok (i := 209) rfl

theorem code_4818 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4818]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3879, some 3880], srcs := [PTX.Opnd.reg 8161] } } :=
  codeSlice_at shardCode_ok (i := 210) rfl

theorem code_4819 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4819]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3881, some 3882], srcs := [PTX.Opnd.reg 8160] } } :=
  codeSlice_at shardCode_ok (i := 211) rfl

theorem code_4820 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4820]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3883, some 3884], srcs := [PTX.Opnd.reg 8159] } } :=
  codeSlice_at shardCode_ok (i := 212) rfl

theorem code_4821 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4821]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3885, some 3886], srcs := [PTX.Opnd.reg 8158] } } :=
  codeSlice_at shardCode_ok (i := 213) rfl

theorem code_4822 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4822]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3887, some 3888], srcs := [PTX.Opnd.reg 8157] } } :=
  codeSlice_at shardCode_ok (i := 214) rfl

theorem code_4823 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4823]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3889, some 3890], srcs := [PTX.Opnd.reg 8156] } } :=
  codeSlice_at shardCode_ok (i := 215) rfl

theorem code_4824 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4824]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3891, some 3892], srcs := [PTX.Opnd.reg 8155] } } :=
  codeSlice_at shardCode_ok (i := 216) rfl

theorem code_4825 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4825]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3893, some 3894], srcs := [PTX.Opnd.reg 8154] } } :=
  codeSlice_at shardCode_ok (i := 217) rfl

theorem code_4826 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4826]? = some
    { guard := none,
      op := PTX.Op.tcSt 3223 [PTX.Opnd.reg 3893, PTX.Opnd.reg 3894, PTX.Opnd.reg 3891, PTX.Opnd.reg
          3892, PTX.Opnd.reg 3889, PTX.Opnd.reg 3890, PTX.Opnd.reg 3887, PTX.Opnd.reg 3888,
          PTX.Opnd.reg 3885, PTX.Opnd.reg 3886, PTX.Opnd.reg 3883, PTX.Opnd.reg 3884, PTX.Opnd.reg
          3881, PTX.Opnd.reg 3882, PTX.Opnd.reg 3879, PTX.Opnd.reg 3880]
        (PTX.TcShape.s32x32b) } :=
  codeSlice_at shardCode_ok (i := 218) rfl

theorem code_4827 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4827]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3895, some 3896], srcs := [PTX.Opnd.reg 8169] } } :=
  codeSlice_at shardCode_ok (i := 219) rfl

theorem code_4828 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4828]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3897, some 3898], srcs := [PTX.Opnd.reg 8168] } } :=
  codeSlice_at shardCode_ok (i := 220) rfl

theorem code_4829 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4829]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3899, some 3900], srcs := [PTX.Opnd.reg 8167] } } :=
  codeSlice_at shardCode_ok (i := 221) rfl

theorem code_4830 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4830]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3901, some 3902], srcs := [PTX.Opnd.reg 8166] } } :=
  codeSlice_at shardCode_ok (i := 222) rfl

theorem code_4831 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4831]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3903, some 3904], srcs := [PTX.Opnd.reg 8165] } } :=
  codeSlice_at shardCode_ok (i := 223) rfl

theorem code_4832 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4832]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3905, some 3906], srcs := [PTX.Opnd.reg 8164] } } :=
  codeSlice_at shardCode_ok (i := 224) rfl

theorem code_4833 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4833]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3907, some 3908], srcs := [PTX.Opnd.reg 8163] } } :=
  codeSlice_at shardCode_ok (i := 225) rfl

theorem code_4834 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4834]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3909, some 3910], srcs := [PTX.Opnd.reg 8162] } } :=
  codeSlice_at shardCode_ok (i := 226) rfl

theorem code_4835 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4835]? = some
    { guard := none,
      op := PTX.Op.tcSt 3226 [PTX.Opnd.reg 3909, PTX.Opnd.reg 3910, PTX.Opnd.reg 3907, PTX.Opnd.reg
          3908, PTX.Opnd.reg 3905, PTX.Opnd.reg 3906, PTX.Opnd.reg 3903, PTX.Opnd.reg 3904,
          PTX.Opnd.reg 3901, PTX.Opnd.reg 3902, PTX.Opnd.reg 3899, PTX.Opnd.reg 3900, PTX.Opnd.reg
          3897, PTX.Opnd.reg 3898, PTX.Opnd.reg 3895, PTX.Opnd.reg 3896]
        (PTX.TcShape.s32x32b) } :=
  codeSlice_at shardCode_ok (i := 227) rfl

theorem code_4836 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4836]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3911, some 3912], srcs := [PTX.Opnd.reg 8177] } } :=
  codeSlice_at shardCode_ok (i := 228) rfl

theorem code_4837 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4837]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3913, some 3914], srcs := [PTX.Opnd.reg 8176] } } :=
  codeSlice_at shardCode_ok (i := 229) rfl

theorem code_4838 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4838]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3915, some 3916], srcs := [PTX.Opnd.reg 8175] } } :=
  codeSlice_at shardCode_ok (i := 230) rfl

theorem code_4839 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4839]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3917, some 3918], srcs := [PTX.Opnd.reg 8174] } } :=
  codeSlice_at shardCode_ok (i := 231) rfl

theorem code_4840 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4840]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3919, some 3920], srcs := [PTX.Opnd.reg 8173] } } :=
  codeSlice_at shardCode_ok (i := 232) rfl

theorem code_4841 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4841]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3921, some 3922], srcs := [PTX.Opnd.reg 8172] } } :=
  codeSlice_at shardCode_ok (i := 233) rfl

theorem code_4842 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4842]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3923, some 3924], srcs := [PTX.Opnd.reg 8171] } } :=
  codeSlice_at shardCode_ok (i := 234) rfl

theorem code_4843 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4843]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3925, some 3926], srcs := [PTX.Opnd.reg 8170] } } :=
  codeSlice_at shardCode_ok (i := 235) rfl

theorem code_4844 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4844]? = some
    { guard := none,
      op := PTX.Op.tcSt 3225 [PTX.Opnd.reg 3925, PTX.Opnd.reg 3926, PTX.Opnd.reg 3923, PTX.Opnd.reg
          3924, PTX.Opnd.reg 3921, PTX.Opnd.reg 3922, PTX.Opnd.reg 3919, PTX.Opnd.reg 3920,
          PTX.Opnd.reg 3917, PTX.Opnd.reg 3918, PTX.Opnd.reg 3915, PTX.Opnd.reg 3916, PTX.Opnd.reg
          3913, PTX.Opnd.reg 3914, PTX.Opnd.reg 3911, PTX.Opnd.reg 3912]
        (PTX.TcShape.s32x32b) } :=
  codeSlice_at shardCode_ok (i := 236) rfl

theorem code_4845 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4845]? = some
    { guard := none, op := PTX.Op.tcWaitSt } :=
  codeSlice_at shardCode_ok (i := 237) rfl

theorem code_4846 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4846]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 3927],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 238) rfl

theorem code_4847 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4847]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 3217 96 (PTX.Opnd.imm 0) (PTX.Opnd.reg 3927) false true
        (PTX.MbarScope.cta) (some 8186) } :=
  codeSlice_at shardCode_ok (i := 239) rfl

theorem code_4848 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4848]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3928, some 3929], srcs := [PTX.Opnd.reg 8185] } } :=
  codeSlice_at shardCode_ok (i := 240) rfl

theorem code_4849 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4849]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3930, some 3931], srcs := [PTX.Opnd.reg 8184] } } :=
  codeSlice_at shardCode_ok (i := 241) rfl

theorem code_4850 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4850]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3932, some 3933], srcs := [PTX.Opnd.reg 8183] } } :=
  codeSlice_at shardCode_ok (i := 242) rfl

theorem code_4851 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4851]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3934, some 3935], srcs := [PTX.Opnd.reg 8182] } } :=
  codeSlice_at shardCode_ok (i := 243) rfl

theorem code_4852 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4852]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3936, some 3937], srcs := [PTX.Opnd.reg 8181] } } :=
  codeSlice_at shardCode_ok (i := 244) rfl

theorem code_4853 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4853]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3938, some 3939], srcs := [PTX.Opnd.reg 8180] } } :=
  codeSlice_at shardCode_ok (i := 245) rfl

theorem code_4854 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4854]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3940, some 3941], srcs := [PTX.Opnd.reg 8179] } } :=
  codeSlice_at shardCode_ok (i := 246) rfl

theorem code_4855 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4855]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3942, some 3943], srcs := [PTX.Opnd.reg 8178] } } :=
  codeSlice_at shardCode_ok (i := 247) rfl

theorem code_4856 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4856]? = some
    { guard := none,
      op := PTX.Op.tcSt 3224 [PTX.Opnd.reg 3942, PTX.Opnd.reg 3943, PTX.Opnd.reg 3940, PTX.Opnd.reg
          3941, PTX.Opnd.reg 3938, PTX.Opnd.reg 3939, PTX.Opnd.reg 3936, PTX.Opnd.reg 3937,
          PTX.Opnd.reg 3934, PTX.Opnd.reg 3935, PTX.Opnd.reg 3932, PTX.Opnd.reg 3933, PTX.Opnd.reg
          3930, PTX.Opnd.reg 3931, PTX.Opnd.reg 3928, PTX.Opnd.reg 3929]
        (PTX.TcShape.s32x32b) } :=
  codeSlice_at shardCode_ok (i := 248) rfl

theorem code_4857 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4857]? = some
    { guard := none, op := PTX.Op.tcWaitSt } :=
  codeSlice_at shardCode_ok (i := 249) rfl

theorem code_4858 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4858]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.barWarp, ty := none, dsts := [], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 250) rfl

theorem code_4859 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4859]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 3944, some 623], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 251) rfl

theorem code_4860 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4860]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 624],
          srcs := [PTX.Opnd.reg 623] } } :=
  codeSlice_at shardCode_ok (i := 252) rfl

theorem code_4861 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4861]? = some
    { guard := some (624, false), op := PTX.Op.bra 4868 false } :=
  codeSlice_at shardCode_ok (i := 253) rfl

theorem code_4862 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4862]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 625], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 254) rfl

theorem code_4863 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4863]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 1048],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 625] } } :=
  codeSlice_at shardCode_ok (i := 255) rfl

theorem code_4864 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4864]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 16,
          sat := false, dsts := [some 3945], srcs := [PTX.Opnd.reg 1048, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 256) rfl

theorem code_4865 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4865]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3946], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 3945] } } :=
  codeSlice_at shardCode_ok (i := 257) rfl

theorem code_4866 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4866]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 3947],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 258) rfl

theorem code_4867 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4867]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 3946 112 (PTX.Opnd.imm 0) (PTX.Opnd.reg 3947) false true
        (PTX.MbarScope.cta) (some 8187) } :=
  codeSlice_at shardCode_ok (i := 259) rfl

theorem code_4868 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4868]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 626], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 260) rfl

theorem code_4869 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4869]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 1049],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 626] } } :=
  codeSlice_at shardCode_ok (i := 261) rfl

theorem code_4870 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4870]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 16,
          sat := false, dsts := [some 3950], srcs := [PTX.Opnd.reg 1049, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 262) rfl

theorem code_4871 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4871]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3951], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 3950] } } :=
  codeSlice_at shardCode_ok (i := 263) rfl

theorem code_4872 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4872]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3948], srcs := [PTX.Opnd.reg 3951, PTX.Opnd.imm 192] } } :=
  codeSlice_at shardCode_ok (i := 264) rfl

theorem code_4873 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4873]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 3949],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 265) rfl

theorem code_4874 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4874]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9753 3948 0 (PTX.Opnd.reg 3949) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 266) rfl

theorem code_4875 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4875]? = some
    { guard := some (9753, false), op := PTX.Op.bra 4877 true } :=
  codeSlice_at shardCode_ok (i := 267) rfl

theorem code_4876 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4876]? = some
    { guard := none, op := PTX.Op.bra 4874 true } :=
  codeSlice_at shardCode_ok (i := 268) rfl

theorem code_4877 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4877]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8188],
          srcs := [PTX.Opnd.reg 1231, PTX.Opnd.reg 1232] } } :=
  codeSlice_at shardCode_ok (i := 269) rfl

theorem code_4878 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4878]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8189],
          srcs := [PTX.Opnd.reg 1233, PTX.Opnd.reg 1234] } } :=
  codeSlice_at shardCode_ok (i := 270) rfl

theorem code_4879 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4879]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8190],
          srcs := [PTX.Opnd.reg 1235, PTX.Opnd.reg 1236] } } :=
  codeSlice_at shardCode_ok (i := 271) rfl

theorem code_4880 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4880]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8191],
          srcs := [PTX.Opnd.reg 1237, PTX.Opnd.reg 1238] } } :=
  codeSlice_at shardCode_ok (i := 272) rfl

theorem code_4881 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4881]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8192],
          srcs := [PTX.Opnd.reg 1239, PTX.Opnd.reg 1240] } } :=
  codeSlice_at shardCode_ok (i := 273) rfl

theorem code_4882 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4882]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8193],
          srcs := [PTX.Opnd.reg 8188, PTX.Opnd.reg 8192] } } :=
  codeSlice_at shardCode_ok (i := 274) rfl

theorem code_4883 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4883]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8194],
          srcs := [PTX.Opnd.reg 1241, PTX.Opnd.reg 1242] } } :=
  codeSlice_at shardCode_ok (i := 275) rfl

theorem code_4884 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4884]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8195],
          srcs := [PTX.Opnd.reg 8189, PTX.Opnd.reg 8194] } } :=
  codeSlice_at shardCode_ok (i := 276) rfl

theorem code_4885 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4885]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8196],
          srcs := [PTX.Opnd.reg 1243, PTX.Opnd.reg 1244] } } :=
  codeSlice_at shardCode_ok (i := 277) rfl

theorem code_4886 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4886]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8197],
          srcs := [PTX.Opnd.reg 8190, PTX.Opnd.reg 8196] } } :=
  codeSlice_at shardCode_ok (i := 278) rfl

theorem code_4887 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4887]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8198],
          srcs := [PTX.Opnd.reg 1245, PTX.Opnd.reg 1246] } } :=
  codeSlice_at shardCode_ok (i := 279) rfl

theorem code_4888 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4888]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8199],
          srcs := [PTX.Opnd.reg 8191, PTX.Opnd.reg 8198] } } :=
  codeSlice_at shardCode_ok (i := 280) rfl

theorem code_4889 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4889]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8200],
          srcs := [PTX.Opnd.reg 1247, PTX.Opnd.reg 1248] } } :=
  codeSlice_at shardCode_ok (i := 281) rfl

theorem code_4890 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4890]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8201],
          srcs := [PTX.Opnd.reg 8193, PTX.Opnd.reg 8200] } } :=
  codeSlice_at shardCode_ok (i := 282) rfl

theorem code_4891 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4891]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8202],
          srcs := [PTX.Opnd.reg 1249, PTX.Opnd.reg 1250] } } :=
  codeSlice_at shardCode_ok (i := 283) rfl

theorem code_4892 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4892]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8203],
          srcs := [PTX.Opnd.reg 8195, PTX.Opnd.reg 8202] } } :=
  codeSlice_at shardCode_ok (i := 284) rfl

theorem code_4893 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4893]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8204],
          srcs := [PTX.Opnd.reg 1251, PTX.Opnd.reg 1252] } } :=
  codeSlice_at shardCode_ok (i := 285) rfl

theorem code_4894 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4894]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8205],
          srcs := [PTX.Opnd.reg 8197, PTX.Opnd.reg 8204] } } :=
  codeSlice_at shardCode_ok (i := 286) rfl

theorem code_4895 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4895]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8206],
          srcs := [PTX.Opnd.reg 1253, PTX.Opnd.reg 1254] } } :=
  codeSlice_at shardCode_ok (i := 287) rfl

theorem code_4896 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4896]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8207],
          srcs := [PTX.Opnd.reg 8199, PTX.Opnd.reg 8206] } } :=
  codeSlice_at shardCode_ok (i := 288) rfl

theorem code_4897 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4897]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8208],
          srcs := [PTX.Opnd.reg 1255, PTX.Opnd.reg 1256] } } :=
  codeSlice_at shardCode_ok (i := 289) rfl

theorem code_4898 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4898]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8209],
          srcs := [PTX.Opnd.reg 8201, PTX.Opnd.reg 8208] } } :=
  codeSlice_at shardCode_ok (i := 290) rfl

theorem code_4899 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4899]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8210],
          srcs := [PTX.Opnd.reg 1257, PTX.Opnd.reg 1258] } } :=
  codeSlice_at shardCode_ok (i := 291) rfl

theorem code_4900 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4900]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8211],
          srcs := [PTX.Opnd.reg 8203, PTX.Opnd.reg 8210] } } :=
  codeSlice_at shardCode_ok (i := 292) rfl

theorem code_4901 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4901]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8212],
          srcs := [PTX.Opnd.reg 1259, PTX.Opnd.reg 1260] } } :=
  codeSlice_at shardCode_ok (i := 293) rfl

theorem code_4902 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4902]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8213],
          srcs := [PTX.Opnd.reg 8205, PTX.Opnd.reg 8212] } } :=
  codeSlice_at shardCode_ok (i := 294) rfl

theorem code_4903 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4903]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8214],
          srcs := [PTX.Opnd.reg 1261, PTX.Opnd.reg 1262] } } :=
  codeSlice_at shardCode_ok (i := 295) rfl

theorem code_4904 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4904]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8215],
          srcs := [PTX.Opnd.reg 8207, PTX.Opnd.reg 8214] } } :=
  codeSlice_at shardCode_ok (i := 296) rfl

theorem code_4905 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4905]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8216],
          srcs := [PTX.Opnd.reg 1263, PTX.Opnd.reg 1264] } } :=
  codeSlice_at shardCode_ok (i := 297) rfl

theorem code_4906 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4906]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8217],
          srcs := [PTX.Opnd.reg 8209, PTX.Opnd.reg 8216] } } :=
  codeSlice_at shardCode_ok (i := 298) rfl

theorem code_4907 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4907]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8218],
          srcs := [PTX.Opnd.reg 1265, PTX.Opnd.reg 1266] } } :=
  codeSlice_at shardCode_ok (i := 299) rfl

theorem code_4908 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4908]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8219],
          srcs := [PTX.Opnd.reg 8211, PTX.Opnd.reg 8218] } } :=
  codeSlice_at shardCode_ok (i := 300) rfl

theorem code_4909 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4909]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8220],
          srcs := [PTX.Opnd.reg 1267, PTX.Opnd.reg 1268] } } :=
  codeSlice_at shardCode_ok (i := 301) rfl

theorem code_4910 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4910]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8221],
          srcs := [PTX.Opnd.reg 8213, PTX.Opnd.reg 8220] } } :=
  codeSlice_at shardCode_ok (i := 302) rfl

theorem code_4911 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4911]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8222],
          srcs := [PTX.Opnd.reg 1269, PTX.Opnd.reg 1270] } } :=
  codeSlice_at shardCode_ok (i := 303) rfl

theorem code_4912 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4912]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8223],
          srcs := [PTX.Opnd.reg 8215, PTX.Opnd.reg 8222] } } :=
  codeSlice_at shardCode_ok (i := 304) rfl

theorem code_4913 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4913]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8224],
          srcs := [PTX.Opnd.reg 1271, PTX.Opnd.reg 1272] } } :=
  codeSlice_at shardCode_ok (i := 305) rfl

theorem code_4914 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4914]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8225],
          srcs := [PTX.Opnd.reg 8217, PTX.Opnd.reg 8224] } } :=
  codeSlice_at shardCode_ok (i := 306) rfl

theorem code_4915 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4915]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8226],
          srcs := [PTX.Opnd.reg 1273, PTX.Opnd.reg 1274] } } :=
  codeSlice_at shardCode_ok (i := 307) rfl

theorem code_4916 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4916]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8227],
          srcs := [PTX.Opnd.reg 8219, PTX.Opnd.reg 8226] } } :=
  codeSlice_at shardCode_ok (i := 308) rfl

theorem code_4917 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4917]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8228],
          srcs := [PTX.Opnd.reg 1275, PTX.Opnd.reg 1276] } } :=
  codeSlice_at shardCode_ok (i := 309) rfl

theorem code_4918 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4918]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8229],
          srcs := [PTX.Opnd.reg 8221, PTX.Opnd.reg 8228] } } :=
  codeSlice_at shardCode_ok (i := 310) rfl

theorem code_4919 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4919]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8230],
          srcs := [PTX.Opnd.reg 1277, PTX.Opnd.reg 1278] } } :=
  codeSlice_at shardCode_ok (i := 311) rfl

theorem code_4920 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4920]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8231],
          srcs := [PTX.Opnd.reg 8223, PTX.Opnd.reg 8230] } } :=
  codeSlice_at shardCode_ok (i := 312) rfl

theorem code_4921 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4921]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8232],
          srcs := [PTX.Opnd.reg 1279, PTX.Opnd.reg 1280] } } :=
  codeSlice_at shardCode_ok (i := 313) rfl

theorem code_4922 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4922]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8233],
          srcs := [PTX.Opnd.reg 8225, PTX.Opnd.reg 8232] } } :=
  codeSlice_at shardCode_ok (i := 314) rfl

theorem code_4923 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4923]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8234],
          srcs := [PTX.Opnd.reg 1281, PTX.Opnd.reg 1282] } } :=
  codeSlice_at shardCode_ok (i := 315) rfl

theorem code_4924 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4924]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8235],
          srcs := [PTX.Opnd.reg 8227, PTX.Opnd.reg 8234] } } :=
  codeSlice_at shardCode_ok (i := 316) rfl

theorem code_4925 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4925]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8236],
          srcs := [PTX.Opnd.reg 1283, PTX.Opnd.reg 1284] } } :=
  codeSlice_at shardCode_ok (i := 317) rfl

theorem code_4926 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4926]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8237],
          srcs := [PTX.Opnd.reg 8229, PTX.Opnd.reg 8236] } } :=
  codeSlice_at shardCode_ok (i := 318) rfl

theorem code_4927 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4927]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8238],
          srcs := [PTX.Opnd.reg 1285, PTX.Opnd.reg 1286] } } :=
  codeSlice_at shardCode_ok (i := 319) rfl

theorem code_4928 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4928]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8239],
          srcs := [PTX.Opnd.reg 8231, PTX.Opnd.reg 8238] } } :=
  codeSlice_at shardCode_ok (i := 320) rfl

theorem code_4929 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4929]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8240],
          srcs := [PTX.Opnd.reg 1287, PTX.Opnd.reg 1288] } } :=
  codeSlice_at shardCode_ok (i := 321) rfl

theorem code_4930 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4930]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8241],
          srcs := [PTX.Opnd.reg 8233, PTX.Opnd.reg 8240] } } :=
  codeSlice_at shardCode_ok (i := 322) rfl

theorem code_4931 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4931]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8242],
          srcs := [PTX.Opnd.reg 1289, PTX.Opnd.reg 1290] } } :=
  codeSlice_at shardCode_ok (i := 323) rfl

theorem code_4932 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4932]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8243],
          srcs := [PTX.Opnd.reg 8235, PTX.Opnd.reg 8242] } } :=
  codeSlice_at shardCode_ok (i := 324) rfl

theorem code_4933 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4933]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8244],
          srcs := [PTX.Opnd.reg 1291, PTX.Opnd.reg 1292] } } :=
  codeSlice_at shardCode_ok (i := 325) rfl

theorem code_4934 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4934]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8245],
          srcs := [PTX.Opnd.reg 8237, PTX.Opnd.reg 8244] } } :=
  codeSlice_at shardCode_ok (i := 326) rfl

theorem code_4935 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4935]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8246],
          srcs := [PTX.Opnd.reg 1293, PTX.Opnd.reg 1294] } } :=
  codeSlice_at shardCode_ok (i := 327) rfl

theorem code_4936 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4936]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8247],
          srcs := [PTX.Opnd.reg 8239, PTX.Opnd.reg 8246] } } :=
  codeSlice_at shardCode_ok (i := 328) rfl

theorem code_4937 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4937]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8248],
          srcs := [PTX.Opnd.reg 1295, PTX.Opnd.reg 1296] } } :=
  codeSlice_at shardCode_ok (i := 329) rfl

theorem code_4938 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4938]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8249],
          srcs := [PTX.Opnd.reg 8241, PTX.Opnd.reg 8248] } } :=
  codeSlice_at shardCode_ok (i := 330) rfl

theorem code_4939 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4939]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8250],
          srcs := [PTX.Opnd.reg 1297, PTX.Opnd.reg 1298] } } :=
  codeSlice_at shardCode_ok (i := 331) rfl

theorem code_4940 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4940]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8251],
          srcs := [PTX.Opnd.reg 8243, PTX.Opnd.reg 8250] } } :=
  codeSlice_at shardCode_ok (i := 332) rfl

theorem code_4941 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4941]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8252],
          srcs := [PTX.Opnd.reg 1299, PTX.Opnd.reg 1300] } } :=
  codeSlice_at shardCode_ok (i := 333) rfl

theorem code_4942 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4942]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8253],
          srcs := [PTX.Opnd.reg 8245, PTX.Opnd.reg 8252] } } :=
  codeSlice_at shardCode_ok (i := 334) rfl

theorem code_4943 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4943]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8254],
          srcs := [PTX.Opnd.reg 1301, PTX.Opnd.reg 1302] } } :=
  codeSlice_at shardCode_ok (i := 335) rfl

theorem code_4944 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4944]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8255],
          srcs := [PTX.Opnd.reg 8247, PTX.Opnd.reg 8254] } } :=
  codeSlice_at shardCode_ok (i := 336) rfl

theorem code_4945 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4945]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8256],
          srcs := [PTX.Opnd.reg 1303, PTX.Opnd.reg 1304] } } :=
  codeSlice_at shardCode_ok (i := 337) rfl

theorem code_4946 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4946]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8257],
          srcs := [PTX.Opnd.reg 8249, PTX.Opnd.reg 8256] } } :=
  codeSlice_at shardCode_ok (i := 338) rfl

theorem code_4947 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4947]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8258],
          srcs := [PTX.Opnd.reg 1305, PTX.Opnd.reg 1306] } } :=
  codeSlice_at shardCode_ok (i := 339) rfl

theorem code_4948 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4948]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8259],
          srcs := [PTX.Opnd.reg 8251, PTX.Opnd.reg 8258] } } :=
  codeSlice_at shardCode_ok (i := 340) rfl

theorem code_4949 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4949]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8260],
          srcs := [PTX.Opnd.reg 1307, PTX.Opnd.reg 1308] } } :=
  codeSlice_at shardCode_ok (i := 341) rfl

theorem code_4950 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4950]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8261],
          srcs := [PTX.Opnd.reg 8253, PTX.Opnd.reg 8260] } } :=
  codeSlice_at shardCode_ok (i := 342) rfl

theorem code_4951 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4951]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8262],
          srcs := [PTX.Opnd.reg 1309, PTX.Opnd.reg 1310] } } :=
  codeSlice_at shardCode_ok (i := 343) rfl

theorem code_4952 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4952]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8263],
          srcs := [PTX.Opnd.reg 8255, PTX.Opnd.reg 8262] } } :=
  codeSlice_at shardCode_ok (i := 344) rfl

theorem code_4953 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4953]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8264],
          srcs := [PTX.Opnd.reg 1311, PTX.Opnd.reg 1312] } } :=
  codeSlice_at shardCode_ok (i := 345) rfl

theorem code_4954 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4954]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8265],
          srcs := [PTX.Opnd.reg 8257, PTX.Opnd.reg 8264] } } :=
  codeSlice_at shardCode_ok (i := 346) rfl

theorem code_4955 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4955]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8266],
          srcs := [PTX.Opnd.reg 1313, PTX.Opnd.reg 1314] } } :=
  codeSlice_at shardCode_ok (i := 347) rfl

theorem code_4956 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4956]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8267],
          srcs := [PTX.Opnd.reg 8259, PTX.Opnd.reg 8266] } } :=
  codeSlice_at shardCode_ok (i := 348) rfl

theorem code_4957 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4957]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8268],
          srcs := [PTX.Opnd.reg 1315, PTX.Opnd.reg 1316] } } :=
  codeSlice_at shardCode_ok (i := 349) rfl

theorem code_4958 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4958]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8269],
          srcs := [PTX.Opnd.reg 8261, PTX.Opnd.reg 8268] } } :=
  codeSlice_at shardCode_ok (i := 350) rfl

theorem code_4959 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4959]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8270],
          srcs := [PTX.Opnd.reg 1317, PTX.Opnd.reg 1318] } } :=
  codeSlice_at shardCode_ok (i := 351) rfl

theorem code_4960 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4960]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8271],
          srcs := [PTX.Opnd.reg 8263, PTX.Opnd.reg 8270] } } :=
  codeSlice_at shardCode_ok (i := 352) rfl

theorem code_4961 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4961]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8272],
          srcs := [PTX.Opnd.reg 1319, PTX.Opnd.reg 1320] } } :=
  codeSlice_at shardCode_ok (i := 353) rfl

theorem code_4962 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4962]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8273],
          srcs := [PTX.Opnd.reg 8265, PTX.Opnd.reg 8272] } } :=
  codeSlice_at shardCode_ok (i := 354) rfl

theorem code_4963 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4963]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8274],
          srcs := [PTX.Opnd.reg 1321, PTX.Opnd.reg 1322] } } :=
  codeSlice_at shardCode_ok (i := 355) rfl

theorem code_4964 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4964]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8275],
          srcs := [PTX.Opnd.reg 8267, PTX.Opnd.reg 8274] } } :=
  codeSlice_at shardCode_ok (i := 356) rfl

theorem code_4965 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4965]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8276],
          srcs := [PTX.Opnd.reg 1323, PTX.Opnd.reg 1324] } } :=
  codeSlice_at shardCode_ok (i := 357) rfl

theorem code_4966 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4966]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8277],
          srcs := [PTX.Opnd.reg 8269, PTX.Opnd.reg 8276] } } :=
  codeSlice_at shardCode_ok (i := 358) rfl

theorem code_4967 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4967]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8278],
          srcs := [PTX.Opnd.reg 1325, PTX.Opnd.reg 1326] } } :=
  codeSlice_at shardCode_ok (i := 359) rfl

theorem code_4968 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4968]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8279],
          srcs := [PTX.Opnd.reg 8271, PTX.Opnd.reg 8278] } } :=
  codeSlice_at shardCode_ok (i := 360) rfl

theorem code_4969 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4969]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8280],
          srcs := [PTX.Opnd.reg 1327, PTX.Opnd.reg 1328] } } :=
  codeSlice_at shardCode_ok (i := 361) rfl

theorem code_4970 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4970]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8281],
          srcs := [PTX.Opnd.reg 8273, PTX.Opnd.reg 8280] } } :=
  codeSlice_at shardCode_ok (i := 362) rfl

theorem code_4971 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4971]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8282],
          srcs := [PTX.Opnd.reg 1329, PTX.Opnd.reg 1330] } } :=
  codeSlice_at shardCode_ok (i := 363) rfl

theorem code_4972 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4972]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8283],
          srcs := [PTX.Opnd.reg 8275, PTX.Opnd.reg 8282] } } :=
  codeSlice_at shardCode_ok (i := 364) rfl

theorem code_4973 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4973]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8284],
          srcs := [PTX.Opnd.reg 1331, PTX.Opnd.reg 1332] } } :=
  codeSlice_at shardCode_ok (i := 365) rfl

theorem code_4974 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4974]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8285],
          srcs := [PTX.Opnd.reg 8277, PTX.Opnd.reg 8284] } } :=
  codeSlice_at shardCode_ok (i := 366) rfl

theorem code_4975 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4975]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8286],
          srcs := [PTX.Opnd.reg 1333, PTX.Opnd.reg 1334] } } :=
  codeSlice_at shardCode_ok (i := 367) rfl

theorem code_4976 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4976]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8287],
          srcs := [PTX.Opnd.reg 8279, PTX.Opnd.reg 8286] } } :=
  codeSlice_at shardCode_ok (i := 368) rfl

theorem code_4977 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4977]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8288],
          srcs := [PTX.Opnd.reg 1335, PTX.Opnd.reg 1336] } } :=
  codeSlice_at shardCode_ok (i := 369) rfl

theorem code_4978 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4978]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8289],
          srcs := [PTX.Opnd.reg 8281, PTX.Opnd.reg 8288] } } :=
  codeSlice_at shardCode_ok (i := 370) rfl

theorem code_4979 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4979]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8290],
          srcs := [PTX.Opnd.reg 1337, PTX.Opnd.reg 1338] } } :=
  codeSlice_at shardCode_ok (i := 371) rfl

theorem code_4980 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4980]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8291],
          srcs := [PTX.Opnd.reg 8283, PTX.Opnd.reg 8290] } } :=
  codeSlice_at shardCode_ok (i := 372) rfl

theorem code_4981 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4981]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8292],
          srcs := [PTX.Opnd.reg 1339, PTX.Opnd.reg 1340] } } :=
  codeSlice_at shardCode_ok (i := 373) rfl

theorem code_4982 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4982]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8293],
          srcs := [PTX.Opnd.reg 8285, PTX.Opnd.reg 8292] } } :=
  codeSlice_at shardCode_ok (i := 374) rfl

theorem code_4983 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4983]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8294],
          srcs := [PTX.Opnd.reg 1341, PTX.Opnd.reg 1342] } } :=
  codeSlice_at shardCode_ok (i := 375) rfl

theorem code_4984 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4984]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8295],
          srcs := [PTX.Opnd.reg 8287, PTX.Opnd.reg 8294] } } :=
  codeSlice_at shardCode_ok (i := 376) rfl

theorem code_4985 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4985]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8296],
          srcs := [PTX.Opnd.reg 1343, PTX.Opnd.reg 1344] } } :=
  codeSlice_at shardCode_ok (i := 377) rfl

theorem code_4986 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4986]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8297],
          srcs := [PTX.Opnd.reg 8289, PTX.Opnd.reg 8296] } } :=
  codeSlice_at shardCode_ok (i := 378) rfl

theorem code_4987 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4987]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8298],
          srcs := [PTX.Opnd.reg 1345, PTX.Opnd.reg 1346] } } :=
  codeSlice_at shardCode_ok (i := 379) rfl

theorem code_4988 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4988]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8299],
          srcs := [PTX.Opnd.reg 8291, PTX.Opnd.reg 8298] } } :=
  codeSlice_at shardCode_ok (i := 380) rfl

theorem code_4989 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4989]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8300],
          srcs := [PTX.Opnd.reg 1347, PTX.Opnd.reg 1348] } } :=
  codeSlice_at shardCode_ok (i := 381) rfl

theorem code_4990 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4990]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8301],
          srcs := [PTX.Opnd.reg 8293, PTX.Opnd.reg 8300] } } :=
  codeSlice_at shardCode_ok (i := 382) rfl

theorem code_4991 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4991]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8302],
          srcs := [PTX.Opnd.reg 1349, PTX.Opnd.reg 1350] } } :=
  codeSlice_at shardCode_ok (i := 383) rfl

theorem code_4992 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4992]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8303],
          srcs := [PTX.Opnd.reg 8295, PTX.Opnd.reg 8302] } } :=
  codeSlice_at shardCode_ok (i := 384) rfl

theorem code_4993 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4993]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8304],
          srcs := [PTX.Opnd.reg 1351, PTX.Opnd.reg 1352] } } :=
  codeSlice_at shardCode_ok (i := 385) rfl

theorem code_4994 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4994]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8305],
          srcs := [PTX.Opnd.reg 8297, PTX.Opnd.reg 8304] } } :=
  codeSlice_at shardCode_ok (i := 386) rfl

theorem code_4995 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4995]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8306],
          srcs := [PTX.Opnd.reg 1353, PTX.Opnd.reg 1354] } } :=
  codeSlice_at shardCode_ok (i := 387) rfl

theorem code_4996 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4996]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8307],
          srcs := [PTX.Opnd.reg 8299, PTX.Opnd.reg 8306] } } :=
  codeSlice_at shardCode_ok (i := 388) rfl

theorem code_4997 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4997]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8308],
          srcs := [PTX.Opnd.reg 1355, PTX.Opnd.reg 1356] } } :=
  codeSlice_at shardCode_ok (i := 389) rfl

theorem code_4998 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4998]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8309],
          srcs := [PTX.Opnd.reg 8301, PTX.Opnd.reg 8308] } } :=
  codeSlice_at shardCode_ok (i := 390) rfl

theorem code_4999 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4999]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8310],
          srcs := [PTX.Opnd.reg 1357, PTX.Opnd.reg 1358] } } :=
  codeSlice_at shardCode_ok (i := 391) rfl

theorem code_5000 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5000]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8311],
          srcs := [PTX.Opnd.reg 8303, PTX.Opnd.reg 8310] } } :=
  codeSlice_at shardCode_ok (i := 392) rfl

theorem code_5001 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5001]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8312],
          srcs := [PTX.Opnd.reg 8305, PTX.Opnd.reg 8307] } } :=
  codeSlice_at shardCode_ok (i := 393) rfl

theorem code_5002 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5002]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8313],
          srcs := [PTX.Opnd.reg 8309, PTX.Opnd.reg 8311] } } :=
  codeSlice_at shardCode_ok (i := 394) rfl

theorem code_5003 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5003]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8314],
          srcs := [PTX.Opnd.reg 8312, PTX.Opnd.reg 8313] } } :=
  codeSlice_at shardCode_ok (i := 395) rfl

theorem code_5004 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5004]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3952, some 3953], srcs := [PTX.Opnd.reg 8314] } } :=
  codeSlice_at shardCode_ok (i := 396) rfl

theorem code_5005 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5005]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 7257], srcs := [PTX.Opnd.reg 3952, PTX.Opnd.reg 3953] } } :=
  codeSlice_at shardCode_ok (i := 397) rfl

theorem code_5006 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5006]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.min false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3954], srcs := [PTX.Opnd.reg 1228, PTX.Opnd.reg 1226] } } :=
  codeSlice_at shardCode_ok (i := 398) rfl

theorem code_5007 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5007]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3955], srcs := [PTX.Opnd.reg 1226, PTX.Opnd.reg 3954] } } :=
  codeSlice_at shardCode_ok (i := 399) rfl

theorem code_5008 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5008]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.max false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1359], srcs := [PTX.Opnd.reg 3955, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 400) (by kernel_rfl)

theorem code_5009 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5009]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3956], srcs := [PTX.Opnd.reg 1225, PTX.Opnd.imm (-256)] } } :=
  codeSlice_at shardCode_ok (i := 401) (by kernel_rfl)

theorem code_5010 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5010]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3957], srcs := [PTX.Opnd.reg 3956, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 402) (by kernel_rfl)

theorem code_5011 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5011]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 3958], srcs := [PTX.Opnd.reg 3957, PTX.Opnd.imm 25] } } :=
  codeSlice_at shardCode_ok (i := 403) (by kernel_rfl)

theorem code_5012 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5012]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3959], srcs := [PTX.Opnd.reg 3956, PTX.Opnd.reg 3958] } } :=
  codeSlice_at shardCode_ok (i := 404) (by kernel_rfl)

theorem code_5013 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5013]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3960], srcs := [PTX.Opnd.reg 3959, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 405) (by kernel_rfl)

theorem code_5014 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5014]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3961], srcs := [PTX.Opnd.reg 3959, PTX.Opnd.imm (-128)] } } :=
  codeSlice_at shardCode_ok (i := 406) (by kernel_rfl)

theorem code_5015 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5015]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 627],
          srcs := [PTX.Opnd.reg 3956, PTX.Opnd.reg 3961] } } :=
  codeSlice_at shardCode_ok (i := 407) (by kernel_rfl)

theorem code_5016 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5016]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 628], srcs := [PTX.Opnd.reg 3956, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 408) (by kernel_rfl)

theorem code_5017 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5017]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 629],
          srcs := [PTX.Opnd.reg 628, PTX.Opnd.reg 627] } } :=
  codeSlice_at shardCode_ok (i := 409) (by kernel_rfl)

theorem code_5018 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5018]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3962],
          srcs := [PTX.Opnd.imm (-1), PTX.Opnd.imm 0, PTX.Opnd.reg 629] } } :=
  codeSlice_at shardCode_ok (i := 410) (by kernel_rfl)

theorem code_5019 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5019]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1360], srcs := [PTX.Opnd.reg 3960, PTX.Opnd.reg 3962] } } :=
  codeSlice_at shardCode_ok (i := 411) (by kernel_rfl)

theorem code_5020 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5020]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3963], srcs := [PTX.Opnd.reg 1229, PTX.Opnd.reg 1359] } } :=
  codeSlice_at shardCode_ok (i := 412) (by kernel_rfl)

theorem code_5021 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5021]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 630], srcs := [PTX.Opnd.reg 3963, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 413) (by kernel_rfl)

theorem code_5022 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5022]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7258],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 414) (by kernel_rfl)

theorem code_5023 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5023]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7253],
          srcs := [PTX.Opnd.reg 7258] } } :=
  codeSlice_at shardCode_ok (i := 415) (by kernel_rfl)

theorem code_5024 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5024]? = some
    { guard := some (630, false), op := PTX.Op.bra 6654 false } :=
  codeSlice_at shardCode_ok (i := 416) (by kernel_rfl)

theorem code_5025 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5025]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7248], srcs := [PTX.Opnd.reg 1359, PTX.Opnd.reg 1226] } } :=
  codeSlice_at shardCode_ok (i := 417) (by kernel_rfl)

theorem code_5026 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5026]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.max false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1361], srcs := [PTX.Opnd.reg 1360, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 418) (by kernel_rfl)

theorem code_5027 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5027]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7253],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 419) (by kernel_rfl)

theorem code_5028 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5028]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7249],
          srcs := [PTX.Opnd.reg 1229] } } :=
  codeSlice_at shardCode_ok (i := 420) (by kernel_rfl)

theorem code_5029 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5029]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7250],
          srcs := [PTX.Opnd.reg 7253] } } :=
  codeSlice_at shardCode_ok (i := 421) (by kernel_rfl)

theorem code_5030 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5030]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7258],
          srcs := [PTX.Opnd.reg 7253] } } :=
  codeSlice_at shardCode_ok (i := 422) (by kernel_rfl)

theorem code_5031 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5031]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7251],
          srcs := [PTX.Opnd.reg 7256] } } :=
  codeSlice_at shardCode_ok (i := 423) (by kernel_rfl)

theorem code_5032 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5032]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 631], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 424) (by kernel_rfl)

theorem code_5033 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5033]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3966],
          srcs := [PTX.Opnd.imm 128, PTX.Opnd.imm 0, PTX.Opnd.reg 631] } } :=
  codeSlice_at shardCode_ok (i := 425) (by kernel_rfl)

theorem code_5034 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5034]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 3967],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.tid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 426) (by kernel_rfl)

theorem code_5035 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5035]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3968], srcs := [PTX.Opnd.reg 3967, PTX.Opnd.imm 16] } } :=
  codeSlice_at shardCode_ok (i := 427) (by kernel_rfl)

theorem code_5036 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5036]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3969], srcs := [PTX.Opnd.reg 3968, PTX.Opnd.imm 6291456] } } :=
  codeSlice_at shardCode_ok (i := 428) (by kernel_rfl)

theorem code_5037 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5037]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3970], srcs := [PTX.Opnd.reg 3966, PTX.Opnd.reg 3969] } } :=
  codeSlice_at shardCode_ok (i := 429) (by kernel_rfl)

theorem code_5038 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5038]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3971], srcs := [PTX.Opnd.reg 3970, PTX.Opnd.imm 96] } } :=
  codeSlice_at shardCode_ok (i := 430) (by kernel_rfl)

theorem code_5039 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5039]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3972], srcs := [PTX.Opnd.reg 3970, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 431) (by kernel_rfl)

theorem code_5040 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5040]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3973], srcs := [PTX.Opnd.reg 3970, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 432) (by kernel_rfl)

theorem code_5041 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5041]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3974], srcs := [PTX.Opnd.reg 3967, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 433) (by kernel_rfl)

theorem code_5042 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5042]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3975], srcs := [PTX.Opnd.reg 3974, PTX.Opnd.imm 16256] } } :=
  codeSlice_at shardCode_ok (i := 434) (by kernel_rfl)

theorem code_5043 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5043]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3976], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 3975] } } :=
  codeSlice_at shardCode_ok (i := 435) (by kernel_rfl)

theorem code_5044 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5044]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3977],
          srcs := [PTX.Opnd.imm 32768, PTX.Opnd.imm 0, PTX.Opnd.reg 631] } } :=
  codeSlice_at shardCode_ok (i := 436) (by kernel_rfl)

theorem code_5045 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5045]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3978], srcs := [PTX.Opnd.reg 3976, PTX.Opnd.reg 3977] } } :=
  codeSlice_at shardCode_ok (i := 437) (by kernel_rfl)

theorem code_5046 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5046]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3979], srcs := [PTX.Opnd.reg 3978, PTX.Opnd.imm 183408] } } :=
  codeSlice_at shardCode_ok (i := 438) (by kernel_rfl)

theorem code_5047 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5047]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 3980], srcs := [PTX.Opnd.reg 3979, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 439) (by kernel_rfl)

theorem code_5048 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5048]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3981], srcs := [PTX.Opnd.reg 3980, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 440) (by kernel_rfl)

theorem code_5049 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5049]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3982], srcs := [PTX.Opnd.reg 3981, PTX.Opnd.reg 3979] } } :=
  codeSlice_at shardCode_ok (i := 441) (by kernel_rfl)

theorem code_5050 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5050]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3983], srcs := [PTX.Opnd.reg 3978, PTX.Opnd.imm 183392] } } :=
  codeSlice_at shardCode_ok (i := 442) (by kernel_rfl)

theorem code_5051 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5051]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 3984], srcs := [PTX.Opnd.reg 3983, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 443) (by kernel_rfl)

theorem code_5052 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5052]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3985], srcs := [PTX.Opnd.reg 3984, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 444) (by kernel_rfl)

theorem code_5053 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5053]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3986], srcs := [PTX.Opnd.reg 3985, PTX.Opnd.reg 3983] } } :=
  codeSlice_at shardCode_ok (i := 445) (by kernel_rfl)

theorem code_5054 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5054]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3987], srcs := [PTX.Opnd.reg 3978, PTX.Opnd.imm 183376] } } :=
  codeSlice_at shardCode_ok (i := 446) (by kernel_rfl)

theorem code_5055 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5055]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 3988], srcs := [PTX.Opnd.reg 3987, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 447) (by kernel_rfl)

theorem code_5056 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5056]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3989], srcs := [PTX.Opnd.reg 3988, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 448) (by kernel_rfl)

theorem code_5057 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5057]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3990], srcs := [PTX.Opnd.reg 3989, PTX.Opnd.reg 3987] } } :=
  codeSlice_at shardCode_ok (i := 449) (by kernel_rfl)

theorem code_5058 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5058]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3991], srcs := [PTX.Opnd.reg 3978, PTX.Opnd.imm 183360] } } :=
  codeSlice_at shardCode_ok (i := 450) (by kernel_rfl)

theorem code_5059 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5059]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 3992], srcs := [PTX.Opnd.reg 3991, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 451) (by kernel_rfl)

theorem code_5060 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5060]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3993], srcs := [PTX.Opnd.reg 3992, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 452) (by kernel_rfl)

theorem code_5061 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5061]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3994], srcs := [PTX.Opnd.reg 3993, PTX.Opnd.reg 3991] } } :=
  codeSlice_at shardCode_ok (i := 453) (by kernel_rfl)

theorem code_5062 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5062]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3995], srcs := [PTX.Opnd.reg 3978, PTX.Opnd.imm 183344] } } :=
  codeSlice_at shardCode_ok (i := 454) (by kernel_rfl)

theorem code_5063 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5063]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 3996], srcs := [PTX.Opnd.reg 3995, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 455) (by kernel_rfl)

theorem code_5064 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5064]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3997], srcs := [PTX.Opnd.reg 3996, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 456) (by kernel_rfl)

theorem code_5065 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5065]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3998], srcs := [PTX.Opnd.reg 3997, PTX.Opnd.reg 3995] } } :=
  codeSlice_at shardCode_ok (i := 457) (by kernel_rfl)

theorem code_5066 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5066]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3999], srcs := [PTX.Opnd.reg 3978, PTX.Opnd.imm 183328] } } :=
  codeSlice_at shardCode_ok (i := 458) (by kernel_rfl)

theorem code_5067 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5067]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 4000], srcs := [PTX.Opnd.reg 3999, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 459) (by kernel_rfl)

theorem code_5068 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5068]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4001], srcs := [PTX.Opnd.reg 4000, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 460) (by kernel_rfl)

theorem code_5069 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5069]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4002], srcs := [PTX.Opnd.reg 4001, PTX.Opnd.reg 3999] } } :=
  codeSlice_at shardCode_ok (i := 461) (by kernel_rfl)

theorem code_5070 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5070]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 4003], srcs := [PTX.Opnd.reg 3978, PTX.Opnd.imm 183312] } } :=
  codeSlice_at shardCode_ok (i := 462) (by kernel_rfl)

theorem code_5071 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5071]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 4004], srcs := [PTX.Opnd.reg 4003, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 463) (by kernel_rfl)

theorem code_5072 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5072]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4005], srcs := [PTX.Opnd.reg 4004, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 464) (by kernel_rfl)

theorem code_5073 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5073]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4006], srcs := [PTX.Opnd.reg 4005, PTX.Opnd.reg 4003] } } :=
  codeSlice_at shardCode_ok (i := 465) (by kernel_rfl)

theorem code_5074 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5074]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 4007], srcs := [PTX.Opnd.reg 3978, PTX.Opnd.imm 167024] } } :=
  codeSlice_at shardCode_ok (i := 466) (by kernel_rfl)

theorem code_5075 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5075]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 4008], srcs := [PTX.Opnd.reg 4007, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 467) (by kernel_rfl)

theorem code_5076 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5076]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4009], srcs := [PTX.Opnd.reg 4008, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 468) (by kernel_rfl)

theorem code_5077 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5077]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4010], srcs := [PTX.Opnd.reg 4009, PTX.Opnd.reg 4007] } } :=
  codeSlice_at shardCode_ok (i := 469) (by kernel_rfl)

theorem code_5078 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5078]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 4011], srcs := [PTX.Opnd.reg 3978, PTX.Opnd.imm 167008] } } :=
  codeSlice_at shardCode_ok (i := 470) (by kernel_rfl)

theorem code_5079 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5079]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 4012], srcs := [PTX.Opnd.reg 4011, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 471) (by kernel_rfl)

theorem code_5080 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5080]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4013], srcs := [PTX.Opnd.reg 4012, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 472) (by kernel_rfl)

theorem code_5081 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5081]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4014], srcs := [PTX.Opnd.reg 4013, PTX.Opnd.reg 4011] } } :=
  codeSlice_at shardCode_ok (i := 473) (by kernel_rfl)

theorem code_5082 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5082]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 4015], srcs := [PTX.Opnd.reg 3978, PTX.Opnd.imm 166992] } } :=
  codeSlice_at shardCode_ok (i := 474) (by kernel_rfl)

theorem code_5083 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5083]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 4016], srcs := [PTX.Opnd.reg 4015, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 475) (by kernel_rfl)

theorem code_5084 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5084]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4017], srcs := [PTX.Opnd.reg 4016, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 476) (by kernel_rfl)

theorem code_5085 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5085]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4018], srcs := [PTX.Opnd.reg 4017, PTX.Opnd.reg 4015] } } :=
  codeSlice_at shardCode_ok (i := 477) (by kernel_rfl)

theorem code_5086 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5086]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 4019], srcs := [PTX.Opnd.reg 3978, PTX.Opnd.imm 166976] } } :=
  codeSlice_at shardCode_ok (i := 478) (by kernel_rfl)

theorem code_5087 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5087]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 4020], srcs := [PTX.Opnd.reg 4019, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 479) (by kernel_rfl)

theorem code_5088 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5088]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4021], srcs := [PTX.Opnd.reg 4020, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 480) (by kernel_rfl)

theorem code_5089 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5089]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4022], srcs := [PTX.Opnd.reg 4021, PTX.Opnd.reg 4019] } } :=
  codeSlice_at shardCode_ok (i := 481) (by kernel_rfl)

theorem code_5090 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5090]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 4023], srcs := [PTX.Opnd.reg 3978, PTX.Opnd.imm 166960] } } :=
  codeSlice_at shardCode_ok (i := 482) (by kernel_rfl)

theorem code_5091 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5091]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 4024], srcs := [PTX.Opnd.reg 4023, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 483) (by kernel_rfl)

theorem code_5092 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5092]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4025], srcs := [PTX.Opnd.reg 4024, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 484) (by kernel_rfl)

theorem code_5093 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5093]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4026], srcs := [PTX.Opnd.reg 4025, PTX.Opnd.reg 4023] } } :=
  codeSlice_at shardCode_ok (i := 485) (by kernel_rfl)

theorem code_5094 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5094]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 4027], srcs := [PTX.Opnd.reg 3978, PTX.Opnd.imm 166944] } } :=
  codeSlice_at shardCode_ok (i := 486) (by kernel_rfl)

theorem code_5095 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5095]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 4028], srcs := [PTX.Opnd.reg 4027, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 487) (by kernel_rfl)

theorem code_5096 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5096]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4029], srcs := [PTX.Opnd.reg 4028, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 488) (by kernel_rfl)

theorem code_5097 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5097]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4030], srcs := [PTX.Opnd.reg 4029, PTX.Opnd.reg 4027] } } :=
  codeSlice_at shardCode_ok (i := 489) (by kernel_rfl)

theorem code_5098 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5098]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 4031], srcs := [PTX.Opnd.reg 3978, PTX.Opnd.imm 166928] } } :=
  codeSlice_at shardCode_ok (i := 490) (by kernel_rfl)

theorem code_5099 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5099]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 4032], srcs := [PTX.Opnd.reg 4031, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 491) (by kernel_rfl)

theorem code_5100 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5100]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4033], srcs := [PTX.Opnd.reg 4032, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 492) (by kernel_rfl)

theorem code_5101 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5101]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4034], srcs := [PTX.Opnd.reg 4033, PTX.Opnd.reg 4031] } } :=
  codeSlice_at shardCode_ok (i := 493) (by kernel_rfl)

theorem code_5102 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5102]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4035], srcs := [PTX.Opnd.reg 3967, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 494) (by kernel_rfl)

theorem code_5103 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5103]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 632], srcs := [PTX.Opnd.reg 4035, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 495) (by kernel_rfl)

theorem code_5104 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5104]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7249], srcs := [PTX.Opnd.reg 7249, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 496) (by kernel_rfl)

theorem code_5105 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5105]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 1050],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 631] } } :=
  codeSlice_at shardCode_ok (i := 497) (by kernel_rfl)

theorem code_5106 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5106]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 16,
          sat := false, dsts := [some 4036], srcs := [PTX.Opnd.reg 1050, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 498) (by kernel_rfl)

theorem code_5107 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5107]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 4037], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 4036] } } :=
  codeSlice_at shardCode_ok (i := 499) (by kernel_rfl)

theorem code_5108 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5108]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3964], srcs := [PTX.Opnd.reg 4037, PTX.Opnd.imm 80] } } :=
  codeSlice_at shardCode_ok (i := 500) (by kernel_rfl)

theorem code_5109 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5109]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9754 3964 0 (PTX.Opnd.reg 7253) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 501) (by kernel_rfl)

theorem code_5110 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5110]? = some
    { guard := some (9754, false), op := PTX.Op.bra 5112 true } :=
  codeSlice_at shardCode_ok (i := 502) (by kernel_rfl)

theorem code_5111 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5111]? = some
    { guard := none, op := PTX.Op.bra 5109 true } :=
  codeSlice_at shardCode_ok (i := 503) (by kernel_rfl)

theorem code_5112 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5112]? = some
    { guard := none,
      op := PTX.Op.tcLd [4038, 4039, 4040, 4041, 4042, 4043, 4044, 4045, 4046, 4047, 4048, 4049,
          4050, 4051, 4052, 4053, 4054, 4055, 4056, 4057, 4058, 4059, 4060, 4061, 4062, 4063, 4064,
          4065, 4066, 4067, 4068, 4069] 3970 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 504) (by kernel_rfl)

theorem code_5113 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5113]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7382],
          srcs := [PTX.Opnd.reg 4068, PTX.Opnd.reg 4069] } } :=
  codeSlice_at shardCode_ok (i := 505) (by kernel_rfl)

theorem code_5114 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5114]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7381],
          srcs := [PTX.Opnd.reg 4066, PTX.Opnd.reg 4067] } } :=
  codeSlice_at shardCode_ok (i := 506) (by kernel_rfl)

theorem code_5115 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5115]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7380],
          srcs := [PTX.Opnd.reg 4064, PTX.Opnd.reg 4065] } } :=
  codeSlice_at shardCode_ok (i := 507) (by kernel_rfl)

theorem code_5116 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5116]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7379],
          srcs := [PTX.Opnd.reg 4062, PTX.Opnd.reg 4063] } } :=
  codeSlice_at shardCode_ok (i := 508) (by kernel_rfl)

theorem code_5117 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5117]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7378],
          srcs := [PTX.Opnd.reg 4060, PTX.Opnd.reg 4061] } } :=
  codeSlice_at shardCode_ok (i := 509) (by kernel_rfl)

theorem code_5118 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5118]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7377],
          srcs := [PTX.Opnd.reg 4058, PTX.Opnd.reg 4059] } } :=
  codeSlice_at shardCode_ok (i := 510) (by kernel_rfl)

theorem code_5119 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5119]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7376],
          srcs := [PTX.Opnd.reg 4056, PTX.Opnd.reg 4057] } } :=
  codeSlice_at shardCode_ok (i := 511) (by kernel_rfl)

end PTX.Kernels.TmlFa4Fwd.Flow

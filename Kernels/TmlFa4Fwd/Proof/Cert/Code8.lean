-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Cert.Shard8

@[expose] public section

set_option linter.style.longLine false

namespace PTX.Kernels.TmlFa4Fwd.Flow
open PTX PTX.V5.Cert PTX.Kernels.TmlFa4Fwd.Proof.Shard8

theorem code_4096 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4096]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 556], srcs := [PTX.Opnd.reg 3423, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 0) rfl

theorem code_4097 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4097]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3424, some 3425], srcs := [PTX.Opnd.reg 7959] } } :=
  codeSlice_at shardCode_ok (i := 1) rfl

theorem code_4098 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4098]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3426],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3424, PTX.Opnd.reg 556] } } :=
  codeSlice_at shardCode_ok (i := 2) rfl

theorem code_4099 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4099]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 557],
          srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 3) rfl

theorem code_4100 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4100]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3427],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3425, PTX.Opnd.reg 557] } } :=
  codeSlice_at shardCode_ok (i := 4) rfl

theorem code_4101 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4101]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3428], srcs := [PTX.Opnd.imm 96, PTX.Opnd.reg 3235] } } :=
  codeSlice_at shardCode_ok (i := 5) rfl

theorem code_4102 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4102]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.max false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3085], srcs := [PTX.Opnd.reg 3428, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 6) rfl

theorem code_4103 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4103]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 3084], srcs := [PTX.Opnd.reg 3080, PTX.Opnd.reg 3085] } } :=
  codeSlice_at shardCode_ok (i := 7) rfl

theorem code_4104 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4104]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3429], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 8) rfl

theorem code_4105 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4105]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 558], srcs := [PTX.Opnd.reg 3429, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 9) rfl

theorem code_4106 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4106]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3430, some 3431], srcs := [PTX.Opnd.reg 7961] } } :=
  codeSlice_at shardCode_ok (i := 10) rfl

theorem code_4107 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4107]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3432],
          srcs := [PTX.Opnd.reg 3430, PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 558] } } :=
  codeSlice_at shardCode_ok (i := 11) rfl

theorem code_4108 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4108]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3433], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 12) rfl

theorem code_4109 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4109]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 559], srcs := [PTX.Opnd.reg 3433, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 13) rfl

theorem code_4110 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4110]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3434],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3431, PTX.Opnd.reg 559] } } :=
  codeSlice_at shardCode_ok (i := 14) rfl

theorem code_4111 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4111]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3435], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 15) rfl

theorem code_4112 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4112]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 560], srcs := [PTX.Opnd.reg 3435, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 16) rfl

theorem code_4113 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4113]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3436, some 3437], srcs := [PTX.Opnd.reg 7963] } } :=
  codeSlice_at shardCode_ok (i := 17) rfl

theorem code_4114 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4114]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3438],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3436, PTX.Opnd.reg 560] } } :=
  codeSlice_at shardCode_ok (i := 18) rfl

theorem code_4115 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4115]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3439], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 19) rfl

theorem code_4116 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4116]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 561], srcs := [PTX.Opnd.reg 3439, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 20) rfl

theorem code_4117 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4117]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3440],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3437, PTX.Opnd.reg 561] } } :=
  codeSlice_at shardCode_ok (i := 21) rfl

theorem code_4118 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4118]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3441], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 16] } } :=
  codeSlice_at shardCode_ok (i := 22) rfl

theorem code_4119 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4119]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 562], srcs := [PTX.Opnd.reg 3441, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 23) rfl

theorem code_4120 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4120]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3442, some 3443], srcs := [PTX.Opnd.reg 7965] } } :=
  codeSlice_at shardCode_ok (i := 24) rfl

theorem code_4121 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4121]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3444],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3442, PTX.Opnd.reg 562] } } :=
  codeSlice_at shardCode_ok (i := 25) rfl

theorem code_4122 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4122]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3445], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 26) rfl

theorem code_4123 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4123]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 563], srcs := [PTX.Opnd.reg 3445, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 27) rfl

theorem code_4124 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4124]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3446],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3443, PTX.Opnd.reg 563] } } :=
  codeSlice_at shardCode_ok (i := 28) rfl

theorem code_4125 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4125]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3447], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 29) rfl

theorem code_4126 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4126]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 564], srcs := [PTX.Opnd.reg 3447, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 30) rfl

theorem code_4127 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4127]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3448, some 3449], srcs := [PTX.Opnd.reg 7967] } } :=
  codeSlice_at shardCode_ok (i := 31) rfl

theorem code_4128 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4128]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3450],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3448, PTX.Opnd.reg 564] } } :=
  codeSlice_at shardCode_ok (i := 32) rfl

theorem code_4129 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4129]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3451], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 33) rfl

theorem code_4130 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4130]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 565], srcs := [PTX.Opnd.reg 3451, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 34) rfl

theorem code_4131 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4131]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3452],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3449, PTX.Opnd.reg 565] } } :=
  codeSlice_at shardCode_ok (i := 35) rfl

theorem code_4132 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4132]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3453], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 256] } } :=
  codeSlice_at shardCode_ok (i := 36) rfl

theorem code_4133 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4133]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 566], srcs := [PTX.Opnd.reg 3453, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 37) rfl

theorem code_4134 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4134]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3454, some 3455], srcs := [PTX.Opnd.reg 7969] } } :=
  codeSlice_at shardCode_ok (i := 38) rfl

theorem code_4135 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4135]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3456],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3454, PTX.Opnd.reg 566] } } :=
  codeSlice_at shardCode_ok (i := 39) rfl

theorem code_4136 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4136]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3457], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 512] } } :=
  codeSlice_at shardCode_ok (i := 40) rfl

theorem code_4137 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4137]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 567], srcs := [PTX.Opnd.reg 3457, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 41) rfl

theorem code_4138 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4138]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3458],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3455, PTX.Opnd.reg 567] } } :=
  codeSlice_at shardCode_ok (i := 42) rfl

theorem code_4139 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4139]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3459], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 1024] } } :=
  codeSlice_at shardCode_ok (i := 43) rfl

theorem code_4140 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4140]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 568], srcs := [PTX.Opnd.reg 3459, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 44) rfl

theorem code_4141 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4141]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3460, some 3461], srcs := [PTX.Opnd.reg 7971] } } :=
  codeSlice_at shardCode_ok (i := 45) rfl

theorem code_4142 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4142]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3462],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3460, PTX.Opnd.reg 568] } } :=
  codeSlice_at shardCode_ok (i := 46) rfl

theorem code_4143 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4143]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3463], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 47) rfl

theorem code_4144 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4144]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 569], srcs := [PTX.Opnd.reg 3463, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 48) rfl

theorem code_4145 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4145]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3464],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3461, PTX.Opnd.reg 569] } } :=
  codeSlice_at shardCode_ok (i := 49) rfl

theorem code_4146 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4146]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3465], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 4096] } } :=
  codeSlice_at shardCode_ok (i := 50) rfl

theorem code_4147 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4147]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 570], srcs := [PTX.Opnd.reg 3465, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 51) rfl

theorem code_4148 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4148]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3466, some 3467], srcs := [PTX.Opnd.reg 7973] } } :=
  codeSlice_at shardCode_ok (i := 52) rfl

theorem code_4149 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4149]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3468],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3466, PTX.Opnd.reg 570] } } :=
  codeSlice_at shardCode_ok (i := 53) rfl

theorem code_4150 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4150]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3469], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 8192] } } :=
  codeSlice_at shardCode_ok (i := 54) rfl

theorem code_4151 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4151]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 571], srcs := [PTX.Opnd.reg 3469, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 55) rfl

theorem code_4152 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4152]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3470],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3467, PTX.Opnd.reg 571] } } :=
  codeSlice_at shardCode_ok (i := 56) rfl

theorem code_4153 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4153]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3471], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 16384] } } :=
  codeSlice_at shardCode_ok (i := 57) rfl

theorem code_4154 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4154]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 572], srcs := [PTX.Opnd.reg 3471, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 58) rfl

theorem code_4155 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4155]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3472, some 3473], srcs := [PTX.Opnd.reg 7975] } } :=
  codeSlice_at shardCode_ok (i := 59) rfl

theorem code_4156 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4156]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3474],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3472, PTX.Opnd.reg 572] } } :=
  codeSlice_at shardCode_ok (i := 60) rfl

theorem code_4157 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4157]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3475], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 32768] } } :=
  codeSlice_at shardCode_ok (i := 61) rfl

theorem code_4158 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4158]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 573], srcs := [PTX.Opnd.reg 3475, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 62) rfl

theorem code_4159 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4159]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3476],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3473, PTX.Opnd.reg 573] } } :=
  codeSlice_at shardCode_ok (i := 63) rfl

theorem code_4160 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4160]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3477], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 65536] } } :=
  codeSlice_at shardCode_ok (i := 64) rfl

theorem code_4161 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4161]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 574], srcs := [PTX.Opnd.reg 3477, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 65) rfl

theorem code_4162 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4162]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3478, some 3479], srcs := [PTX.Opnd.reg 7977] } } :=
  codeSlice_at shardCode_ok (i := 66) rfl

theorem code_4163 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4163]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3480],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3478, PTX.Opnd.reg 574] } } :=
  codeSlice_at shardCode_ok (i := 67) rfl

theorem code_4164 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4164]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3481], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 131072] } } :=
  codeSlice_at shardCode_ok (i := 68) rfl

theorem code_4165 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4165]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 575], srcs := [PTX.Opnd.reg 3481, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 69) rfl

theorem code_4166 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4166]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3482],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3479, PTX.Opnd.reg 575] } } :=
  codeSlice_at shardCode_ok (i := 70) rfl

theorem code_4167 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4167]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3483], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 262144] } } :=
  codeSlice_at shardCode_ok (i := 71) rfl

theorem code_4168 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4168]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 576], srcs := [PTX.Opnd.reg 3483, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 72) rfl

theorem code_4169 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4169]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3484, some 3485], srcs := [PTX.Opnd.reg 7979] } } :=
  codeSlice_at shardCode_ok (i := 73) rfl

theorem code_4170 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4170]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3486],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3484, PTX.Opnd.reg 576] } } :=
  codeSlice_at shardCode_ok (i := 74) rfl

theorem code_4171 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4171]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3487], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 524288] } } :=
  codeSlice_at shardCode_ok (i := 75) rfl

theorem code_4172 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4172]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 577], srcs := [PTX.Opnd.reg 3487, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 76) rfl

theorem code_4173 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4173]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3488],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3485, PTX.Opnd.reg 577] } } :=
  codeSlice_at shardCode_ok (i := 77) rfl

theorem code_4174 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4174]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3489], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 1048576] } } :=
  codeSlice_at shardCode_ok (i := 78) rfl

theorem code_4175 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4175]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 578], srcs := [PTX.Opnd.reg 3489, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 79) rfl

theorem code_4176 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4176]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3490, some 3491], srcs := [PTX.Opnd.reg 7981] } } :=
  codeSlice_at shardCode_ok (i := 80) rfl

theorem code_4177 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4177]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3492],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3490, PTX.Opnd.reg 578] } } :=
  codeSlice_at shardCode_ok (i := 81) rfl

theorem code_4178 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4178]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3493], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 2097152] } } :=
  codeSlice_at shardCode_ok (i := 82) rfl

theorem code_4179 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4179]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 579], srcs := [PTX.Opnd.reg 3493, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 83) rfl

theorem code_4180 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4180]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3494],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3491, PTX.Opnd.reg 579] } } :=
  codeSlice_at shardCode_ok (i := 84) rfl

theorem code_4181 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4181]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3495], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 4194304] } } :=
  codeSlice_at shardCode_ok (i := 85) rfl

theorem code_4182 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4182]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 580], srcs := [PTX.Opnd.reg 3495, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 86) rfl

theorem code_4183 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4183]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3496, some 3497], srcs := [PTX.Opnd.reg 7983] } } :=
  codeSlice_at shardCode_ok (i := 87) rfl

theorem code_4184 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4184]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3498],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3496, PTX.Opnd.reg 580] } } :=
  codeSlice_at shardCode_ok (i := 88) rfl

theorem code_4185 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4185]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3499], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 8388608] } } :=
  codeSlice_at shardCode_ok (i := 89) rfl

theorem code_4186 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4186]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 581], srcs := [PTX.Opnd.reg 3499, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 90) rfl

theorem code_4187 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4187]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3500],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3497, PTX.Opnd.reg 581] } } :=
  codeSlice_at shardCode_ok (i := 91) rfl

theorem code_4188 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4188]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3501], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 16777216] } } :=
  codeSlice_at shardCode_ok (i := 92) rfl

theorem code_4189 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4189]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 582], srcs := [PTX.Opnd.reg 3501, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 93) rfl

theorem code_4190 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4190]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3502, some 3503], srcs := [PTX.Opnd.reg 7985] } } :=
  codeSlice_at shardCode_ok (i := 94) rfl

theorem code_4191 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4191]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3504],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3502, PTX.Opnd.reg 582] } } :=
  codeSlice_at shardCode_ok (i := 95) rfl

theorem code_4192 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4192]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3505], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 33554432] } } :=
  codeSlice_at shardCode_ok (i := 96) rfl

theorem code_4193 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4193]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 583], srcs := [PTX.Opnd.reg 3505, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 97) rfl

theorem code_4194 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4194]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3506],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3503, PTX.Opnd.reg 583] } } :=
  codeSlice_at shardCode_ok (i := 98) rfl

theorem code_4195 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4195]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3507], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 67108864] } } :=
  codeSlice_at shardCode_ok (i := 99) rfl

theorem code_4196 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4196]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 584], srcs := [PTX.Opnd.reg 3507, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 100) rfl

theorem code_4197 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4197]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3508, some 3509], srcs := [PTX.Opnd.reg 7987] } } :=
  codeSlice_at shardCode_ok (i := 101) rfl

theorem code_4198 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4198]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3510],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3508, PTX.Opnd.reg 584] } } :=
  codeSlice_at shardCode_ok (i := 102) rfl

theorem code_4199 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4199]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3511], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 134217728] } } :=
  codeSlice_at shardCode_ok (i := 103) rfl

theorem code_4200 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4200]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 585], srcs := [PTX.Opnd.reg 3511, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 104) rfl

theorem code_4201 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4201]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3512],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3509, PTX.Opnd.reg 585] } } :=
  codeSlice_at shardCode_ok (i := 105) rfl

theorem code_4202 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4202]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3513], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 268435456] } } :=
  codeSlice_at shardCode_ok (i := 106) rfl

theorem code_4203 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4203]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 586], srcs := [PTX.Opnd.reg 3513, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 107) rfl

theorem code_4204 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4204]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3514, some 3515], srcs := [PTX.Opnd.reg 7989] } } :=
  codeSlice_at shardCode_ok (i := 108) rfl

theorem code_4205 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4205]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3516],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3514, PTX.Opnd.reg 586] } } :=
  codeSlice_at shardCode_ok (i := 109) rfl

theorem code_4206 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4206]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3517], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 536870912] } } :=
  codeSlice_at shardCode_ok (i := 110) rfl

theorem code_4207 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4207]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 587], srcs := [PTX.Opnd.reg 3517, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 111) rfl

theorem code_4208 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4208]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3518],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3515, PTX.Opnd.reg 587] } } :=
  codeSlice_at shardCode_ok (i := 112) rfl

theorem code_4209 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4209]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3519], srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm 1073741824] } } :=
  codeSlice_at shardCode_ok (i := 113) rfl

theorem code_4210 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4210]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 588], srcs := [PTX.Opnd.reg 3519, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 114) rfl

theorem code_4211 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4211]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3520, some 3521], srcs := [PTX.Opnd.reg 7991] } } :=
  codeSlice_at shardCode_ok (i := 115) rfl

theorem code_4212 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4212]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3522],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3520, PTX.Opnd.reg 588] } } :=
  codeSlice_at shardCode_ok (i := 116) rfl

theorem code_4213 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4213]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 589],
          srcs := [PTX.Opnd.reg 3084, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 117) rfl

theorem code_4214 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4214]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3523],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3521, PTX.Opnd.reg 589] } } :=
  codeSlice_at shardCode_ok (i := 118) rfl

theorem code_4215 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4215]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3524], srcs := [PTX.Opnd.imm 128, PTX.Opnd.reg 3235] } } :=
  codeSlice_at shardCode_ok (i := 119) rfl

theorem code_4216 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4216]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.max false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3087], srcs := [PTX.Opnd.reg 3524, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 120) rfl

theorem code_4217 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4217]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 3086], srcs := [PTX.Opnd.reg 3080, PTX.Opnd.reg 3087] } } :=
  codeSlice_at shardCode_ok (i := 121) rfl

theorem code_4218 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4218]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3525], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 122) rfl

theorem code_4219 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4219]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 590], srcs := [PTX.Opnd.reg 3525, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 123) rfl

theorem code_4220 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4220]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3526, some 3527], srcs := [PTX.Opnd.reg 7993] } } :=
  codeSlice_at shardCode_ok (i := 124) rfl

theorem code_4221 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4221]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3528],
          srcs := [PTX.Opnd.reg 3526, PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 590] } } :=
  codeSlice_at shardCode_ok (i := 125) rfl

theorem code_4222 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4222]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3529], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 126) rfl

theorem code_4223 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4223]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 591], srcs := [PTX.Opnd.reg 3529, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 127) rfl

theorem code_4224 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4224]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3530],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3527, PTX.Opnd.reg 591] } } :=
  codeSlice_at shardCode_ok (i := 128) rfl

theorem code_4225 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4225]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3531], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 129) rfl

theorem code_4226 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4226]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 592], srcs := [PTX.Opnd.reg 3531, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 130) rfl

theorem code_4227 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4227]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3532, some 3533], srcs := [PTX.Opnd.reg 7995] } } :=
  codeSlice_at shardCode_ok (i := 131) rfl

theorem code_4228 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4228]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3534],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3532, PTX.Opnd.reg 592] } } :=
  codeSlice_at shardCode_ok (i := 132) rfl

theorem code_4229 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4229]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3535], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 133) rfl

theorem code_4230 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4230]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 593], srcs := [PTX.Opnd.reg 3535, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 134) rfl

theorem code_4231 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4231]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3536],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3533, PTX.Opnd.reg 593] } } :=
  codeSlice_at shardCode_ok (i := 135) rfl

theorem code_4232 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4232]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3537], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 16] } } :=
  codeSlice_at shardCode_ok (i := 136) rfl

theorem code_4233 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4233]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 594], srcs := [PTX.Opnd.reg 3537, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 137) rfl

theorem code_4234 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4234]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3538, some 3539], srcs := [PTX.Opnd.reg 7997] } } :=
  codeSlice_at shardCode_ok (i := 138) rfl

theorem code_4235 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4235]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3540],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3538, PTX.Opnd.reg 594] } } :=
  codeSlice_at shardCode_ok (i := 139) rfl

theorem code_4236 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4236]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3541], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 140) rfl

theorem code_4237 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4237]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 595], srcs := [PTX.Opnd.reg 3541, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 141) rfl

theorem code_4238 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4238]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3542],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3539, PTX.Opnd.reg 595] } } :=
  codeSlice_at shardCode_ok (i := 142) rfl

theorem code_4239 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4239]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3543], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 143) rfl

theorem code_4240 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4240]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 596], srcs := [PTX.Opnd.reg 3543, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 144) rfl

theorem code_4241 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4241]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3544, some 3545], srcs := [PTX.Opnd.reg 7999] } } :=
  codeSlice_at shardCode_ok (i := 145) rfl

theorem code_4242 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4242]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3546],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3544, PTX.Opnd.reg 596] } } :=
  codeSlice_at shardCode_ok (i := 146) rfl

theorem code_4243 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4243]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3547], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 147) rfl

theorem code_4244 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4244]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 597], srcs := [PTX.Opnd.reg 3547, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 148) rfl

theorem code_4245 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4245]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3548],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3545, PTX.Opnd.reg 597] } } :=
  codeSlice_at shardCode_ok (i := 149) rfl

theorem code_4246 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4246]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3549], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 256] } } :=
  codeSlice_at shardCode_ok (i := 150) rfl

theorem code_4247 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4247]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 598], srcs := [PTX.Opnd.reg 3549, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 151) rfl

theorem code_4248 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4248]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3550, some 3551], srcs := [PTX.Opnd.reg 8001] } } :=
  codeSlice_at shardCode_ok (i := 152) rfl

theorem code_4249 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4249]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3552],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3550, PTX.Opnd.reg 598] } } :=
  codeSlice_at shardCode_ok (i := 153) rfl

theorem code_4250 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4250]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3553], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 512] } } :=
  codeSlice_at shardCode_ok (i := 154) rfl

theorem code_4251 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4251]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 599], srcs := [PTX.Opnd.reg 3553, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 155) rfl

theorem code_4252 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4252]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3554],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3551, PTX.Opnd.reg 599] } } :=
  codeSlice_at shardCode_ok (i := 156) rfl

theorem code_4253 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4253]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3555], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 1024] } } :=
  codeSlice_at shardCode_ok (i := 157) rfl

theorem code_4254 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4254]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 600], srcs := [PTX.Opnd.reg 3555, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 158) rfl

theorem code_4255 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4255]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3556, some 3557], srcs := [PTX.Opnd.reg 8003] } } :=
  codeSlice_at shardCode_ok (i := 159) rfl

theorem code_4256 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4256]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3558],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3556, PTX.Opnd.reg 600] } } :=
  codeSlice_at shardCode_ok (i := 160) rfl

theorem code_4257 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4257]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3559], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 161) rfl

theorem code_4258 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4258]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 601], srcs := [PTX.Opnd.reg 3559, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 162) rfl

theorem code_4259 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4259]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3560],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3557, PTX.Opnd.reg 601] } } :=
  codeSlice_at shardCode_ok (i := 163) rfl

theorem code_4260 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4260]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3561], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 4096] } } :=
  codeSlice_at shardCode_ok (i := 164) rfl

theorem code_4261 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4261]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 602], srcs := [PTX.Opnd.reg 3561, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 165) rfl

theorem code_4262 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4262]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3562, some 3563], srcs := [PTX.Opnd.reg 8005] } } :=
  codeSlice_at shardCode_ok (i := 166) rfl

theorem code_4263 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4263]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3564],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3562, PTX.Opnd.reg 602] } } :=
  codeSlice_at shardCode_ok (i := 167) rfl

theorem code_4264 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4264]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3565], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 8192] } } :=
  codeSlice_at shardCode_ok (i := 168) rfl

theorem code_4265 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4265]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 603], srcs := [PTX.Opnd.reg 3565, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 169) rfl

theorem code_4266 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4266]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3566],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3563, PTX.Opnd.reg 603] } } :=
  codeSlice_at shardCode_ok (i := 170) rfl

theorem code_4267 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4267]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3567], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 16384] } } :=
  codeSlice_at shardCode_ok (i := 171) rfl

theorem code_4268 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4268]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 604], srcs := [PTX.Opnd.reg 3567, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 172) rfl

theorem code_4269 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4269]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3568, some 3569], srcs := [PTX.Opnd.reg 8007] } } :=
  codeSlice_at shardCode_ok (i := 173) rfl

theorem code_4270 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4270]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3570],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3568, PTX.Opnd.reg 604] } } :=
  codeSlice_at shardCode_ok (i := 174) rfl

theorem code_4271 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4271]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3571], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 32768] } } :=
  codeSlice_at shardCode_ok (i := 175) rfl

theorem code_4272 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4272]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 605], srcs := [PTX.Opnd.reg 3571, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 176) rfl

theorem code_4273 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4273]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3572],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3569, PTX.Opnd.reg 605] } } :=
  codeSlice_at shardCode_ok (i := 177) rfl

theorem code_4274 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4274]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3573], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 65536] } } :=
  codeSlice_at shardCode_ok (i := 178) rfl

theorem code_4275 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4275]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 606], srcs := [PTX.Opnd.reg 3573, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 179) rfl

theorem code_4276 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4276]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3574, some 3575], srcs := [PTX.Opnd.reg 8009] } } :=
  codeSlice_at shardCode_ok (i := 180) rfl

theorem code_4277 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4277]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3576],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3574, PTX.Opnd.reg 606] } } :=
  codeSlice_at shardCode_ok (i := 181) rfl

theorem code_4278 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4278]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3577], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 131072] } } :=
  codeSlice_at shardCode_ok (i := 182) rfl

theorem code_4279 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4279]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 607], srcs := [PTX.Opnd.reg 3577, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 183) rfl

theorem code_4280 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4280]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3578],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3575, PTX.Opnd.reg 607] } } :=
  codeSlice_at shardCode_ok (i := 184) rfl

theorem code_4281 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4281]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3579], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 262144] } } :=
  codeSlice_at shardCode_ok (i := 185) rfl

theorem code_4282 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4282]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 608], srcs := [PTX.Opnd.reg 3579, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 186) rfl

theorem code_4283 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4283]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3580, some 3581], srcs := [PTX.Opnd.reg 8011] } } :=
  codeSlice_at shardCode_ok (i := 187) rfl

theorem code_4284 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4284]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3582],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3580, PTX.Opnd.reg 608] } } :=
  codeSlice_at shardCode_ok (i := 188) rfl

theorem code_4285 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4285]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3583], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 524288] } } :=
  codeSlice_at shardCode_ok (i := 189) rfl

theorem code_4286 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4286]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 609], srcs := [PTX.Opnd.reg 3583, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 190) rfl

theorem code_4287 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4287]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3584],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3581, PTX.Opnd.reg 609] } } :=
  codeSlice_at shardCode_ok (i := 191) rfl

theorem code_4288 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4288]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3585], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 1048576] } } :=
  codeSlice_at shardCode_ok (i := 192) rfl

theorem code_4289 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4289]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 610], srcs := [PTX.Opnd.reg 3585, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 193) rfl

theorem code_4290 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4290]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3586, some 3587], srcs := [PTX.Opnd.reg 8013] } } :=
  codeSlice_at shardCode_ok (i := 194) rfl

theorem code_4291 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4291]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3588],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3586, PTX.Opnd.reg 610] } } :=
  codeSlice_at shardCode_ok (i := 195) rfl

theorem code_4292 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4292]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3589], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 2097152] } } :=
  codeSlice_at shardCode_ok (i := 196) rfl

theorem code_4293 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4293]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 611], srcs := [PTX.Opnd.reg 3589, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 197) rfl

theorem code_4294 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4294]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3590],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3587, PTX.Opnd.reg 611] } } :=
  codeSlice_at shardCode_ok (i := 198) rfl

theorem code_4295 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4295]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3591], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 4194304] } } :=
  codeSlice_at shardCode_ok (i := 199) rfl

theorem code_4296 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4296]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 612], srcs := [PTX.Opnd.reg 3591, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 200) rfl

theorem code_4297 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4297]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3592, some 3593], srcs := [PTX.Opnd.reg 8015] } } :=
  codeSlice_at shardCode_ok (i := 201) rfl

theorem code_4298 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4298]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3594],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3592, PTX.Opnd.reg 612] } } :=
  codeSlice_at shardCode_ok (i := 202) rfl

theorem code_4299 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4299]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3595], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 8388608] } } :=
  codeSlice_at shardCode_ok (i := 203) rfl

theorem code_4300 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4300]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 613], srcs := [PTX.Opnd.reg 3595, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 204) rfl

theorem code_4301 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4301]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3596],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3593, PTX.Opnd.reg 613] } } :=
  codeSlice_at shardCode_ok (i := 205) rfl

theorem code_4302 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4302]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3597], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 16777216] } } :=
  codeSlice_at shardCode_ok (i := 206) rfl

theorem code_4303 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4303]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 614], srcs := [PTX.Opnd.reg 3597, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 207) rfl

theorem code_4304 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4304]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3598, some 3599], srcs := [PTX.Opnd.reg 8017] } } :=
  codeSlice_at shardCode_ok (i := 208) rfl

theorem code_4305 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4305]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3600],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3598, PTX.Opnd.reg 614] } } :=
  codeSlice_at shardCode_ok (i := 209) rfl

theorem code_4306 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4306]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3601], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 33554432] } } :=
  codeSlice_at shardCode_ok (i := 210) rfl

theorem code_4307 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4307]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 615], srcs := [PTX.Opnd.reg 3601, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 211) rfl

theorem code_4308 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4308]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3602],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3599, PTX.Opnd.reg 615] } } :=
  codeSlice_at shardCode_ok (i := 212) rfl

theorem code_4309 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4309]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3603], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 67108864] } } :=
  codeSlice_at shardCode_ok (i := 213) rfl

theorem code_4310 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4310]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 616], srcs := [PTX.Opnd.reg 3603, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 214) rfl

theorem code_4311 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4311]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3604, some 3605], srcs := [PTX.Opnd.reg 8019] } } :=
  codeSlice_at shardCode_ok (i := 215) rfl

theorem code_4312 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4312]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3606],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3604, PTX.Opnd.reg 616] } } :=
  codeSlice_at shardCode_ok (i := 216) rfl

theorem code_4313 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4313]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3607], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 134217728] } } :=
  codeSlice_at shardCode_ok (i := 217) rfl

theorem code_4314 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4314]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 617], srcs := [PTX.Opnd.reg 3607, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 218) rfl

theorem code_4315 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4315]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3608],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3605, PTX.Opnd.reg 617] } } :=
  codeSlice_at shardCode_ok (i := 219) rfl

theorem code_4316 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4316]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3609], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 268435456] } } :=
  codeSlice_at shardCode_ok (i := 220) rfl

theorem code_4317 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4317]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 618], srcs := [PTX.Opnd.reg 3609, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 221) rfl

theorem code_4318 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4318]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3610, some 3611], srcs := [PTX.Opnd.reg 8021] } } :=
  codeSlice_at shardCode_ok (i := 222) rfl

theorem code_4319 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4319]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3612],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3610, PTX.Opnd.reg 618] } } :=
  codeSlice_at shardCode_ok (i := 223) rfl

theorem code_4320 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4320]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3613], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 536870912] } } :=
  codeSlice_at shardCode_ok (i := 224) rfl

theorem code_4321 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4321]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 619], srcs := [PTX.Opnd.reg 3613, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 225) rfl

theorem code_4322 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4322]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3614],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3611, PTX.Opnd.reg 619] } } :=
  codeSlice_at shardCode_ok (i := 226) rfl

theorem code_4323 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4323]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3615], srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm 1073741824] } } :=
  codeSlice_at shardCode_ok (i := 227) rfl

theorem code_4324 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4324]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 620], srcs := [PTX.Opnd.reg 3615, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 228) rfl

theorem code_4325 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4325]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3616, some 3617], srcs := [PTX.Opnd.reg 8023] } } :=
  codeSlice_at shardCode_ok (i := 229) rfl

theorem code_4326 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4326]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3618],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3616, PTX.Opnd.reg 620] } } :=
  codeSlice_at shardCode_ok (i := 230) rfl

theorem code_4327 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4327]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 621],
          srcs := [PTX.Opnd.reg 3086, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 231) rfl

theorem code_4328 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4328]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3619],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3617, PTX.Opnd.reg 621] } } :=
  codeSlice_at shardCode_ok (i := 232) rfl

theorem code_4329 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4329]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3620], srcs := [PTX.Opnd.reg 3240, PTX.Opnd.reg 3242] } } :=
  codeSlice_at shardCode_ok (i := 233) rfl

theorem code_4330 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4330]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3621], srcs := [PTX.Opnd.reg 3246, PTX.Opnd.reg 3248] } } :=
  codeSlice_at shardCode_ok (i := 234) rfl

theorem code_4331 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4331]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3622], srcs := [PTX.Opnd.reg 3252, PTX.Opnd.reg 3254] } } :=
  codeSlice_at shardCode_ok (i := 235) rfl

theorem code_4332 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4332]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3623], srcs := [PTX.Opnd.reg 3258, PTX.Opnd.reg 3260] } } :=
  codeSlice_at shardCode_ok (i := 236) rfl

theorem code_4333 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4333]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3624],
          srcs := [PTX.Opnd.reg 3620, PTX.Opnd.reg 3264, PTX.Opnd.reg 3266] } } :=
  codeSlice_at shardCode_ok (i := 237) rfl

theorem code_4334 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4334]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3625],
          srcs := [PTX.Opnd.reg 3621, PTX.Opnd.reg 3270, PTX.Opnd.reg 3272] } } :=
  codeSlice_at shardCode_ok (i := 238) rfl

theorem code_4335 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4335]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3626],
          srcs := [PTX.Opnd.reg 3622, PTX.Opnd.reg 3276, PTX.Opnd.reg 3278] } } :=
  codeSlice_at shardCode_ok (i := 239) rfl

theorem code_4336 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4336]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3627],
          srcs := [PTX.Opnd.reg 3623, PTX.Opnd.reg 3282, PTX.Opnd.reg 3284] } } :=
  codeSlice_at shardCode_ok (i := 240) rfl

theorem code_4337 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4337]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3628],
          srcs := [PTX.Opnd.reg 3624, PTX.Opnd.reg 3288, PTX.Opnd.reg 3290] } } :=
  codeSlice_at shardCode_ok (i := 241) rfl

theorem code_4338 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4338]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3629],
          srcs := [PTX.Opnd.reg 3625, PTX.Opnd.reg 3294, PTX.Opnd.reg 3296] } } :=
  codeSlice_at shardCode_ok (i := 242) rfl

theorem code_4339 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4339]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3630],
          srcs := [PTX.Opnd.reg 3626, PTX.Opnd.reg 3300, PTX.Opnd.reg 3302] } } :=
  codeSlice_at shardCode_ok (i := 243) rfl

theorem code_4340 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4340]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3631],
          srcs := [PTX.Opnd.reg 3627, PTX.Opnd.reg 3306, PTX.Opnd.reg 3308] } } :=
  codeSlice_at shardCode_ok (i := 244) rfl

theorem code_4341 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4341]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3632],
          srcs := [PTX.Opnd.reg 3628, PTX.Opnd.reg 3312, PTX.Opnd.reg 3314] } } :=
  codeSlice_at shardCode_ok (i := 245) rfl

theorem code_4342 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4342]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3633],
          srcs := [PTX.Opnd.reg 3629, PTX.Opnd.reg 3318, PTX.Opnd.reg 3320] } } :=
  codeSlice_at shardCode_ok (i := 246) rfl

theorem code_4343 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4343]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3634],
          srcs := [PTX.Opnd.reg 3630, PTX.Opnd.reg 3324, PTX.Opnd.reg 3326] } } :=
  codeSlice_at shardCode_ok (i := 247) rfl

theorem code_4344 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4344]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3635],
          srcs := [PTX.Opnd.reg 3631, PTX.Opnd.reg 3330, PTX.Opnd.reg 3331] } } :=
  codeSlice_at shardCode_ok (i := 248) rfl

theorem code_4345 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4345]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3636],
          srcs := [PTX.Opnd.reg 3632, PTX.Opnd.reg 3336, PTX.Opnd.reg 3338] } } :=
  codeSlice_at shardCode_ok (i := 249) rfl

theorem code_4346 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4346]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3637],
          srcs := [PTX.Opnd.reg 3633, PTX.Opnd.reg 3342, PTX.Opnd.reg 3344] } } :=
  codeSlice_at shardCode_ok (i := 250) rfl

theorem code_4347 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4347]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3638],
          srcs := [PTX.Opnd.reg 3634, PTX.Opnd.reg 3348, PTX.Opnd.reg 3350] } } :=
  codeSlice_at shardCode_ok (i := 251) rfl

theorem code_4348 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4348]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3639],
          srcs := [PTX.Opnd.reg 3635, PTX.Opnd.reg 3354, PTX.Opnd.reg 3356] } } :=
  codeSlice_at shardCode_ok (i := 252) rfl

theorem code_4349 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4349]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3640],
          srcs := [PTX.Opnd.reg 3636, PTX.Opnd.reg 3360, PTX.Opnd.reg 3362] } } :=
  codeSlice_at shardCode_ok (i := 253) rfl

theorem code_4350 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4350]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3641],
          srcs := [PTX.Opnd.reg 3637, PTX.Opnd.reg 3366, PTX.Opnd.reg 3368] } } :=
  codeSlice_at shardCode_ok (i := 254) rfl

theorem code_4351 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4351]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3642],
          srcs := [PTX.Opnd.reg 3638, PTX.Opnd.reg 3372, PTX.Opnd.reg 3374] } } :=
  codeSlice_at shardCode_ok (i := 255) rfl

theorem code_4352 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4352]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3643],
          srcs := [PTX.Opnd.reg 3639, PTX.Opnd.reg 3378, PTX.Opnd.reg 3380] } } :=
  codeSlice_at shardCode_ok (i := 256) rfl

theorem code_4353 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4353]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3644],
          srcs := [PTX.Opnd.reg 3640, PTX.Opnd.reg 3384, PTX.Opnd.reg 3386] } } :=
  codeSlice_at shardCode_ok (i := 257) rfl

theorem code_4354 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4354]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3645],
          srcs := [PTX.Opnd.reg 3641, PTX.Opnd.reg 3390, PTX.Opnd.reg 3392] } } :=
  codeSlice_at shardCode_ok (i := 258) rfl

theorem code_4355 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4355]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3646],
          srcs := [PTX.Opnd.reg 3642, PTX.Opnd.reg 3396, PTX.Opnd.reg 3398] } } :=
  codeSlice_at shardCode_ok (i := 259) rfl

theorem code_4356 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4356]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3647],
          srcs := [PTX.Opnd.reg 3643, PTX.Opnd.reg 3402, PTX.Opnd.reg 3404] } } :=
  codeSlice_at shardCode_ok (i := 260) rfl

theorem code_4357 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4357]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3648],
          srcs := [PTX.Opnd.reg 3644, PTX.Opnd.reg 3408, PTX.Opnd.reg 3410] } } :=
  codeSlice_at shardCode_ok (i := 261) rfl

theorem code_4358 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4358]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3649],
          srcs := [PTX.Opnd.reg 3645, PTX.Opnd.reg 3414, PTX.Opnd.reg 3416] } } :=
  codeSlice_at shardCode_ok (i := 262) rfl

theorem code_4359 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4359]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3650],
          srcs := [PTX.Opnd.reg 3646, PTX.Opnd.reg 3420, PTX.Opnd.reg 3422] } } :=
  codeSlice_at shardCode_ok (i := 263) rfl

theorem code_4360 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4360]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3651],
          srcs := [PTX.Opnd.reg 3647, PTX.Opnd.reg 3426, PTX.Opnd.reg 3427] } } :=
  codeSlice_at shardCode_ok (i := 264) rfl

theorem code_4361 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4361]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3652],
          srcs := [PTX.Opnd.reg 3648, PTX.Opnd.reg 3432, PTX.Opnd.reg 3434] } } :=
  codeSlice_at shardCode_ok (i := 265) rfl

theorem code_4362 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4362]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3653],
          srcs := [PTX.Opnd.reg 3649, PTX.Opnd.reg 3438, PTX.Opnd.reg 3440] } } :=
  codeSlice_at shardCode_ok (i := 266) rfl

theorem code_4363 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4363]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3654],
          srcs := [PTX.Opnd.reg 3650, PTX.Opnd.reg 3444, PTX.Opnd.reg 3446] } } :=
  codeSlice_at shardCode_ok (i := 267) rfl

theorem code_4364 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4364]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3655],
          srcs := [PTX.Opnd.reg 3651, PTX.Opnd.reg 3450, PTX.Opnd.reg 3452] } } :=
  codeSlice_at shardCode_ok (i := 268) rfl

theorem code_4365 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4365]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3656],
          srcs := [PTX.Opnd.reg 3652, PTX.Opnd.reg 3456, PTX.Opnd.reg 3458] } } :=
  codeSlice_at shardCode_ok (i := 269) rfl

theorem code_4366 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4366]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3657],
          srcs := [PTX.Opnd.reg 3653, PTX.Opnd.reg 3462, PTX.Opnd.reg 3464] } } :=
  codeSlice_at shardCode_ok (i := 270) rfl

theorem code_4367 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4367]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3658],
          srcs := [PTX.Opnd.reg 3654, PTX.Opnd.reg 3468, PTX.Opnd.reg 3470] } } :=
  codeSlice_at shardCode_ok (i := 271) rfl

theorem code_4368 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4368]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3659],
          srcs := [PTX.Opnd.reg 3655, PTX.Opnd.reg 3474, PTX.Opnd.reg 3476] } } :=
  codeSlice_at shardCode_ok (i := 272) rfl

theorem code_4369 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4369]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3660],
          srcs := [PTX.Opnd.reg 3656, PTX.Opnd.reg 3480, PTX.Opnd.reg 3482] } } :=
  codeSlice_at shardCode_ok (i := 273) rfl

theorem code_4370 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4370]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3661],
          srcs := [PTX.Opnd.reg 3657, PTX.Opnd.reg 3486, PTX.Opnd.reg 3488] } } :=
  codeSlice_at shardCode_ok (i := 274) rfl

theorem code_4371 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4371]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3662],
          srcs := [PTX.Opnd.reg 3658, PTX.Opnd.reg 3492, PTX.Opnd.reg 3494] } } :=
  codeSlice_at shardCode_ok (i := 275) rfl

theorem code_4372 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4372]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3663],
          srcs := [PTX.Opnd.reg 3659, PTX.Opnd.reg 3498, PTX.Opnd.reg 3500] } } :=
  codeSlice_at shardCode_ok (i := 276) rfl

theorem code_4373 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4373]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3664],
          srcs := [PTX.Opnd.reg 3660, PTX.Opnd.reg 3504, PTX.Opnd.reg 3506] } } :=
  codeSlice_at shardCode_ok (i := 277) rfl

theorem code_4374 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4374]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3665],
          srcs := [PTX.Opnd.reg 3661, PTX.Opnd.reg 3510, PTX.Opnd.reg 3512] } } :=
  codeSlice_at shardCode_ok (i := 278) rfl

theorem code_4375 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4375]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3666],
          srcs := [PTX.Opnd.reg 3662, PTX.Opnd.reg 3516, PTX.Opnd.reg 3518] } } :=
  codeSlice_at shardCode_ok (i := 279) rfl

theorem code_4376 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4376]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3667],
          srcs := [PTX.Opnd.reg 3663, PTX.Opnd.reg 3522, PTX.Opnd.reg 3523] } } :=
  codeSlice_at shardCode_ok (i := 280) rfl

theorem code_4377 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4377]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3668],
          srcs := [PTX.Opnd.reg 3664, PTX.Opnd.reg 3528, PTX.Opnd.reg 3530] } } :=
  codeSlice_at shardCode_ok (i := 281) rfl

theorem code_4378 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4378]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3669],
          srcs := [PTX.Opnd.reg 3665, PTX.Opnd.reg 3534, PTX.Opnd.reg 3536] } } :=
  codeSlice_at shardCode_ok (i := 282) rfl

theorem code_4379 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4379]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3670],
          srcs := [PTX.Opnd.reg 3666, PTX.Opnd.reg 3540, PTX.Opnd.reg 3542] } } :=
  codeSlice_at shardCode_ok (i := 283) rfl

theorem code_4380 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4380]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3671],
          srcs := [PTX.Opnd.reg 3667, PTX.Opnd.reg 3546, PTX.Opnd.reg 3548] } } :=
  codeSlice_at shardCode_ok (i := 284) rfl

theorem code_4381 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4381]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3672],
          srcs := [PTX.Opnd.reg 3668, PTX.Opnd.reg 3552, PTX.Opnd.reg 3554] } } :=
  codeSlice_at shardCode_ok (i := 285) rfl

theorem code_4382 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4382]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3673],
          srcs := [PTX.Opnd.reg 3669, PTX.Opnd.reg 3558, PTX.Opnd.reg 3560] } } :=
  codeSlice_at shardCode_ok (i := 286) rfl

theorem code_4383 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4383]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3674],
          srcs := [PTX.Opnd.reg 3670, PTX.Opnd.reg 3564, PTX.Opnd.reg 3566] } } :=
  codeSlice_at shardCode_ok (i := 287) rfl

theorem code_4384 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4384]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3675],
          srcs := [PTX.Opnd.reg 3671, PTX.Opnd.reg 3570, PTX.Opnd.reg 3572] } } :=
  codeSlice_at shardCode_ok (i := 288) rfl

theorem code_4385 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4385]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3676],
          srcs := [PTX.Opnd.reg 3672, PTX.Opnd.reg 3576, PTX.Opnd.reg 3578] } } :=
  codeSlice_at shardCode_ok (i := 289) rfl

theorem code_4386 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4386]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3677],
          srcs := [PTX.Opnd.reg 3673, PTX.Opnd.reg 3582, PTX.Opnd.reg 3584] } } :=
  codeSlice_at shardCode_ok (i := 290) rfl

theorem code_4387 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4387]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3678],
          srcs := [PTX.Opnd.reg 3674, PTX.Opnd.reg 3588, PTX.Opnd.reg 3590] } } :=
  codeSlice_at shardCode_ok (i := 291) rfl

theorem code_4388 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4388]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3679],
          srcs := [PTX.Opnd.reg 3675, PTX.Opnd.reg 3594, PTX.Opnd.reg 3596] } } :=
  codeSlice_at shardCode_ok (i := 292) rfl

theorem code_4389 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4389]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3680],
          srcs := [PTX.Opnd.reg 3676, PTX.Opnd.reg 3600, PTX.Opnd.reg 3602] } } :=
  codeSlice_at shardCode_ok (i := 293) rfl

theorem code_4390 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4390]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3681],
          srcs := [PTX.Opnd.reg 3677, PTX.Opnd.reg 3606, PTX.Opnd.reg 3608] } } :=
  codeSlice_at shardCode_ok (i := 294) rfl

theorem code_4391 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4391]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3682],
          srcs := [PTX.Opnd.reg 3678, PTX.Opnd.reg 3612, PTX.Opnd.reg 3614] } } :=
  codeSlice_at shardCode_ok (i := 295) rfl

theorem code_4392 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4392]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3683],
          srcs := [PTX.Opnd.reg 3679, PTX.Opnd.reg 3618, PTX.Opnd.reg 3619] } } :=
  codeSlice_at shardCode_ok (i := 296) rfl

theorem code_4393 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4393]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3684], srcs := [PTX.Opnd.reg 3680, PTX.Opnd.reg 3681] } } :=
  codeSlice_at shardCode_ok (i := 297) rfl

theorem code_4394 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4394]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 7256],
          srcs := [PTX.Opnd.reg 3684, PTX.Opnd.reg 3682, PTX.Opnd.reg 3683] } } :=
  codeSlice_at shardCode_ok (i := 298) rfl

theorem code_4395 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4395]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.setp (PTX.FCmp.unord (PTX.Cmp.ne)) none,
          ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [], cmpTy := none, rnd := none,
          mode := PTX.FMode.ieee, ftz := false, sat := false, relu := false, oob := false,
          nanMod := false, xorsign := false, absMod := false, dsts := [some 622],
          srcs := [PTX.Opnd.reg 7256, PTX.Opnd.f32imm 4286578688] } } :=
  codeSlice_at shardCode_ok (i := 299) rfl

theorem code_4396 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4396]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3685],
          srcs := [PTX.Opnd.reg 7256, PTX.Opnd.f32imm 0, PTX.Opnd.reg 622] } } :=
  codeSlice_at shardCode_ok (i := 300) rfl

theorem code_4397 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4397]? = some
    { guard := none, op := PTX.Op.barArrive (PTX.Opnd.reg 5127) (PTX.Opnd.imm 64) true } :=
  codeSlice_at shardCode_ok (i := 301) rfl

theorem code_4398 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4398]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.neg, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1230], srcs := [PTX.Opnd.reg 7132] } } :=
  codeSlice_at shardCode_ok (i := 302) rfl

theorem code_4399 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4399]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 3686], srcs := [PTX.Opnd.reg 3685, PTX.Opnd.reg 1230] } } :=
  codeSlice_at shardCode_ok (i := 303) rfl

theorem code_4400 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4400]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8024],
          srcs := [PTX.Opnd.reg 3686, PTX.Opnd.reg 3686] } } :=
  codeSlice_at shardCode_ok (i := 304) rfl

theorem code_4401 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4401]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8025],
          srcs := [PTX.Opnd.reg 3240, PTX.Opnd.reg 3242] } } :=
  codeSlice_at shardCode_ok (i := 305) rfl

theorem code_4402 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4402]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8026],
          srcs := [PTX.Opnd.reg 7132, PTX.Opnd.reg 7132] } } :=
  codeSlice_at shardCode_ok (i := 306) rfl

theorem code_4403 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4403]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8027],
          srcs := [PTX.Opnd.reg 8025, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 307) rfl

theorem code_4404 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4404]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3687, some 3688], srcs := [PTX.Opnd.reg 8027] } } :=
  codeSlice_at shardCode_ok (i := 308) rfl

theorem code_4405 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4405]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8028],
          srcs := [PTX.Opnd.reg 3246, PTX.Opnd.reg 3248] } } :=
  codeSlice_at shardCode_ok (i := 309) rfl

theorem code_4406 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4406]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8029],
          srcs := [PTX.Opnd.reg 8028, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 310) rfl

theorem code_4407 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4407]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3689, some 3690], srcs := [PTX.Opnd.reg 8029] } } :=
  codeSlice_at shardCode_ok (i := 311) rfl

theorem code_4408 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4408]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8030],
          srcs := [PTX.Opnd.reg 3252, PTX.Opnd.reg 3254] } } :=
  codeSlice_at shardCode_ok (i := 312) rfl

theorem code_4409 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4409]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8031],
          srcs := [PTX.Opnd.reg 8030, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 313) rfl

theorem code_4410 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4410]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3691, some 3692], srcs := [PTX.Opnd.reg 8031] } } :=
  codeSlice_at shardCode_ok (i := 314) rfl

theorem code_4411 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4411]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8032],
          srcs := [PTX.Opnd.reg 3258, PTX.Opnd.reg 3260] } } :=
  codeSlice_at shardCode_ok (i := 315) rfl

theorem code_4412 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4412]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8033],
          srcs := [PTX.Opnd.reg 8032, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 316) rfl

theorem code_4413 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4413]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3693, some 3694], srcs := [PTX.Opnd.reg 8033] } } :=
  codeSlice_at shardCode_ok (i := 317) rfl

theorem code_4414 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4414]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8034],
          srcs := [PTX.Opnd.reg 3264, PTX.Opnd.reg 3266] } } :=
  codeSlice_at shardCode_ok (i := 318) rfl

theorem code_4415 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4415]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8035],
          srcs := [PTX.Opnd.reg 8034, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 319) rfl

theorem code_4416 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4416]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3695, some 3696], srcs := [PTX.Opnd.reg 8035] } } :=
  codeSlice_at shardCode_ok (i := 320) rfl

theorem code_4417 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4417]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8036],
          srcs := [PTX.Opnd.reg 3270, PTX.Opnd.reg 3272] } } :=
  codeSlice_at shardCode_ok (i := 321) rfl

theorem code_4418 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4418]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8037],
          srcs := [PTX.Opnd.reg 8036, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 322) rfl

theorem code_4419 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4419]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3697, some 3698], srcs := [PTX.Opnd.reg 8037] } } :=
  codeSlice_at shardCode_ok (i := 323) rfl

theorem code_4420 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4420]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8038],
          srcs := [PTX.Opnd.reg 3276, PTX.Opnd.reg 3278] } } :=
  codeSlice_at shardCode_ok (i := 324) rfl

theorem code_4421 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4421]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8039],
          srcs := [PTX.Opnd.reg 8038, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 325) rfl

theorem code_4422 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4422]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3699, some 3700], srcs := [PTX.Opnd.reg 8039] } } :=
  codeSlice_at shardCode_ok (i := 326) rfl

theorem code_4423 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4423]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8040],
          srcs := [PTX.Opnd.reg 3282, PTX.Opnd.reg 3284] } } :=
  codeSlice_at shardCode_ok (i := 327) rfl

theorem code_4424 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4424]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8041],
          srcs := [PTX.Opnd.reg 8040, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 328) rfl

theorem code_4425 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4425]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3701, some 3702], srcs := [PTX.Opnd.reg 8041] } } :=
  codeSlice_at shardCode_ok (i := 329) rfl

theorem code_4426 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4426]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8042],
          srcs := [PTX.Opnd.reg 3288, PTX.Opnd.reg 3290] } } :=
  codeSlice_at shardCode_ok (i := 330) rfl

theorem code_4427 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4427]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8043],
          srcs := [PTX.Opnd.reg 8042, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 331) rfl

theorem code_4428 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4428]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3703, some 3704], srcs := [PTX.Opnd.reg 8043] } } :=
  codeSlice_at shardCode_ok (i := 332) rfl

theorem code_4429 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4429]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8044],
          srcs := [PTX.Opnd.reg 3294, PTX.Opnd.reg 3296] } } :=
  codeSlice_at shardCode_ok (i := 333) rfl

theorem code_4430 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4430]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8045],
          srcs := [PTX.Opnd.reg 8044, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 334) rfl

theorem code_4431 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4431]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3705, some 3706], srcs := [PTX.Opnd.reg 8045] } } :=
  codeSlice_at shardCode_ok (i := 335) rfl

theorem code_4432 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4432]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8046],
          srcs := [PTX.Opnd.reg 3300, PTX.Opnd.reg 3302] } } :=
  codeSlice_at shardCode_ok (i := 336) rfl

theorem code_4433 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4433]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8047],
          srcs := [PTX.Opnd.reg 8046, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 337) rfl

theorem code_4434 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4434]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3707, some 3708], srcs := [PTX.Opnd.reg 8047] } } :=
  codeSlice_at shardCode_ok (i := 338) rfl

theorem code_4435 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4435]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8048],
          srcs := [PTX.Opnd.reg 3306, PTX.Opnd.reg 3308] } } :=
  codeSlice_at shardCode_ok (i := 339) rfl

theorem code_4436 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4436]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8049],
          srcs := [PTX.Opnd.reg 8048, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 340) rfl

theorem code_4437 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4437]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3709, some 3710], srcs := [PTX.Opnd.reg 8049] } } :=
  codeSlice_at shardCode_ok (i := 341) rfl

theorem code_4438 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4438]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8050],
          srcs := [PTX.Opnd.reg 3312, PTX.Opnd.reg 3314] } } :=
  codeSlice_at shardCode_ok (i := 342) rfl

theorem code_4439 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4439]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8051],
          srcs := [PTX.Opnd.reg 8050, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 343) rfl

theorem code_4440 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4440]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3711, some 3712], srcs := [PTX.Opnd.reg 8051] } } :=
  codeSlice_at shardCode_ok (i := 344) rfl

theorem code_4441 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4441]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8052],
          srcs := [PTX.Opnd.reg 3318, PTX.Opnd.reg 3320] } } :=
  codeSlice_at shardCode_ok (i := 345) rfl

theorem code_4442 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4442]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8053],
          srcs := [PTX.Opnd.reg 8052, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 346) rfl

theorem code_4443 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4443]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3713, some 3714], srcs := [PTX.Opnd.reg 8053] } } :=
  codeSlice_at shardCode_ok (i := 347) rfl

theorem code_4444 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4444]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8054],
          srcs := [PTX.Opnd.reg 3324, PTX.Opnd.reg 3326] } } :=
  codeSlice_at shardCode_ok (i := 348) rfl

theorem code_4445 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4445]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8055],
          srcs := [PTX.Opnd.reg 8054, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 349) rfl

theorem code_4446 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4446]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3715, some 3716], srcs := [PTX.Opnd.reg 8055] } } :=
  codeSlice_at shardCode_ok (i := 350) rfl

theorem code_4447 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4447]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8056],
          srcs := [PTX.Opnd.reg 3330, PTX.Opnd.reg 3331] } } :=
  codeSlice_at shardCode_ok (i := 351) rfl

theorem code_4448 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4448]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8057],
          srcs := [PTX.Opnd.reg 8056, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 352) rfl

theorem code_4449 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4449]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3717, some 3718], srcs := [PTX.Opnd.reg 8057] } } :=
  codeSlice_at shardCode_ok (i := 353) rfl

theorem code_4450 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4450]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8058],
          srcs := [PTX.Opnd.reg 3336, PTX.Opnd.reg 3338] } } :=
  codeSlice_at shardCode_ok (i := 354) rfl

theorem code_4451 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4451]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8059],
          srcs := [PTX.Opnd.reg 8058, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 355) rfl

theorem code_4452 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4452]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3719, some 3720], srcs := [PTX.Opnd.reg 8059] } } :=
  codeSlice_at shardCode_ok (i := 356) rfl

theorem code_4453 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4453]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8060],
          srcs := [PTX.Opnd.reg 3342, PTX.Opnd.reg 3344] } } :=
  codeSlice_at shardCode_ok (i := 357) rfl

theorem code_4454 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4454]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8061],
          srcs := [PTX.Opnd.reg 8060, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 358) rfl

theorem code_4455 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4455]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3721, some 3722], srcs := [PTX.Opnd.reg 8061] } } :=
  codeSlice_at shardCode_ok (i := 359) rfl

theorem code_4456 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4456]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8062],
          srcs := [PTX.Opnd.reg 3348, PTX.Opnd.reg 3350] } } :=
  codeSlice_at shardCode_ok (i := 360) rfl

theorem code_4457 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4457]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8063],
          srcs := [PTX.Opnd.reg 8062, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 361) rfl

theorem code_4458 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4458]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3723, some 3724], srcs := [PTX.Opnd.reg 8063] } } :=
  codeSlice_at shardCode_ok (i := 362) rfl

theorem code_4459 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4459]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8064],
          srcs := [PTX.Opnd.reg 3354, PTX.Opnd.reg 3356] } } :=
  codeSlice_at shardCode_ok (i := 363) rfl

theorem code_4460 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4460]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8065],
          srcs := [PTX.Opnd.reg 8064, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 364) rfl

theorem code_4461 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4461]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3725, some 3726], srcs := [PTX.Opnd.reg 8065] } } :=
  codeSlice_at shardCode_ok (i := 365) rfl

theorem code_4462 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4462]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8066],
          srcs := [PTX.Opnd.reg 3360, PTX.Opnd.reg 3362] } } :=
  codeSlice_at shardCode_ok (i := 366) rfl

theorem code_4463 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4463]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8067],
          srcs := [PTX.Opnd.reg 8066, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 367) rfl

theorem code_4464 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4464]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3727, some 3728], srcs := [PTX.Opnd.reg 8067] } } :=
  codeSlice_at shardCode_ok (i := 368) rfl

theorem code_4465 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4465]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8068],
          srcs := [PTX.Opnd.reg 3366, PTX.Opnd.reg 3368] } } :=
  codeSlice_at shardCode_ok (i := 369) rfl

theorem code_4466 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4466]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8069],
          srcs := [PTX.Opnd.reg 8068, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 370) rfl

theorem code_4467 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4467]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3729, some 3730], srcs := [PTX.Opnd.reg 8069] } } :=
  codeSlice_at shardCode_ok (i := 371) rfl

theorem code_4468 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4468]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8070],
          srcs := [PTX.Opnd.reg 3372, PTX.Opnd.reg 3374] } } :=
  codeSlice_at shardCode_ok (i := 372) rfl

theorem code_4469 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4469]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8071],
          srcs := [PTX.Opnd.reg 8070, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 373) rfl

theorem code_4470 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4470]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3731, some 3732], srcs := [PTX.Opnd.reg 8071] } } :=
  codeSlice_at shardCode_ok (i := 374) rfl

theorem code_4471 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4471]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8072],
          srcs := [PTX.Opnd.reg 3378, PTX.Opnd.reg 3380] } } :=
  codeSlice_at shardCode_ok (i := 375) rfl

theorem code_4472 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4472]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8073],
          srcs := [PTX.Opnd.reg 8072, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 376) rfl

theorem code_4473 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4473]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3733, some 3734], srcs := [PTX.Opnd.reg 8073] } } :=
  codeSlice_at shardCode_ok (i := 377) rfl

theorem code_4474 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4474]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8074],
          srcs := [PTX.Opnd.reg 3384, PTX.Opnd.reg 3386] } } :=
  codeSlice_at shardCode_ok (i := 378) rfl

theorem code_4475 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4475]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8075],
          srcs := [PTX.Opnd.reg 8074, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 379) rfl

theorem code_4476 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4476]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3735, some 3736], srcs := [PTX.Opnd.reg 8075] } } :=
  codeSlice_at shardCode_ok (i := 380) rfl

theorem code_4477 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4477]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8076],
          srcs := [PTX.Opnd.reg 3390, PTX.Opnd.reg 3392] } } :=
  codeSlice_at shardCode_ok (i := 381) rfl

theorem code_4478 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4478]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8077],
          srcs := [PTX.Opnd.reg 8076, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 382) rfl

theorem code_4479 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4479]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3737, some 3738], srcs := [PTX.Opnd.reg 8077] } } :=
  codeSlice_at shardCode_ok (i := 383) rfl

theorem code_4480 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4480]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8078],
          srcs := [PTX.Opnd.reg 3396, PTX.Opnd.reg 3398] } } :=
  codeSlice_at shardCode_ok (i := 384) rfl

theorem code_4481 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4481]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8079],
          srcs := [PTX.Opnd.reg 8078, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 385) rfl

theorem code_4482 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4482]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3739, some 3740], srcs := [PTX.Opnd.reg 8079] } } :=
  codeSlice_at shardCode_ok (i := 386) rfl

theorem code_4483 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4483]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8080],
          srcs := [PTX.Opnd.reg 3402, PTX.Opnd.reg 3404] } } :=
  codeSlice_at shardCode_ok (i := 387) rfl

theorem code_4484 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4484]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8081],
          srcs := [PTX.Opnd.reg 8080, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 388) rfl

theorem code_4485 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4485]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3741, some 3742], srcs := [PTX.Opnd.reg 8081] } } :=
  codeSlice_at shardCode_ok (i := 389) rfl

theorem code_4486 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4486]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8082],
          srcs := [PTX.Opnd.reg 3408, PTX.Opnd.reg 3410] } } :=
  codeSlice_at shardCode_ok (i := 390) rfl

theorem code_4487 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4487]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8083],
          srcs := [PTX.Opnd.reg 8082, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 391) rfl

theorem code_4488 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4488]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3743, some 3744], srcs := [PTX.Opnd.reg 8083] } } :=
  codeSlice_at shardCode_ok (i := 392) rfl

theorem code_4489 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4489]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8084],
          srcs := [PTX.Opnd.reg 3414, PTX.Opnd.reg 3416] } } :=
  codeSlice_at shardCode_ok (i := 393) rfl

theorem code_4490 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4490]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8085],
          srcs := [PTX.Opnd.reg 8084, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 394) rfl

theorem code_4491 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4491]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3745, some 3746], srcs := [PTX.Opnd.reg 8085] } } :=
  codeSlice_at shardCode_ok (i := 395) rfl

theorem code_4492 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4492]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8086],
          srcs := [PTX.Opnd.reg 3420, PTX.Opnd.reg 3422] } } :=
  codeSlice_at shardCode_ok (i := 396) rfl

theorem code_4493 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4493]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8087],
          srcs := [PTX.Opnd.reg 8086, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 397) rfl

theorem code_4494 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4494]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3747, some 3748], srcs := [PTX.Opnd.reg 8087] } } :=
  codeSlice_at shardCode_ok (i := 398) rfl

theorem code_4495 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4495]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8088],
          srcs := [PTX.Opnd.reg 3426, PTX.Opnd.reg 3427] } } :=
  codeSlice_at shardCode_ok (i := 399) rfl

theorem code_4496 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4496]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8089],
          srcs := [PTX.Opnd.reg 8088, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 400) (by kernel_rfl)

theorem code_4497 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4497]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3749, some 3750], srcs := [PTX.Opnd.reg 8089] } } :=
  codeSlice_at shardCode_ok (i := 401) (by kernel_rfl)

theorem code_4498 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4498]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8090],
          srcs := [PTX.Opnd.reg 3432, PTX.Opnd.reg 3434] } } :=
  codeSlice_at shardCode_ok (i := 402) (by kernel_rfl)

theorem code_4499 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4499]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8091],
          srcs := [PTX.Opnd.reg 8090, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 403) (by kernel_rfl)

theorem code_4500 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4500]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3751, some 3752], srcs := [PTX.Opnd.reg 8091] } } :=
  codeSlice_at shardCode_ok (i := 404) (by kernel_rfl)

theorem code_4501 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4501]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8092],
          srcs := [PTX.Opnd.reg 3438, PTX.Opnd.reg 3440] } } :=
  codeSlice_at shardCode_ok (i := 405) (by kernel_rfl)

theorem code_4502 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4502]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8093],
          srcs := [PTX.Opnd.reg 8092, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 406) (by kernel_rfl)

theorem code_4503 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4503]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3753, some 3754], srcs := [PTX.Opnd.reg 8093] } } :=
  codeSlice_at shardCode_ok (i := 407) (by kernel_rfl)

theorem code_4504 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4504]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8094],
          srcs := [PTX.Opnd.reg 3444, PTX.Opnd.reg 3446] } } :=
  codeSlice_at shardCode_ok (i := 408) (by kernel_rfl)

theorem code_4505 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4505]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8095],
          srcs := [PTX.Opnd.reg 8094, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 409) (by kernel_rfl)

theorem code_4506 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4506]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3755, some 3756], srcs := [PTX.Opnd.reg 8095] } } :=
  codeSlice_at shardCode_ok (i := 410) (by kernel_rfl)

theorem code_4507 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4507]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8096],
          srcs := [PTX.Opnd.reg 3450, PTX.Opnd.reg 3452] } } :=
  codeSlice_at shardCode_ok (i := 411) (by kernel_rfl)

theorem code_4508 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4508]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8097],
          srcs := [PTX.Opnd.reg 8096, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 412) (by kernel_rfl)

theorem code_4509 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4509]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3757, some 3758], srcs := [PTX.Opnd.reg 8097] } } :=
  codeSlice_at shardCode_ok (i := 413) (by kernel_rfl)

theorem code_4510 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4510]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8098],
          srcs := [PTX.Opnd.reg 3456, PTX.Opnd.reg 3458] } } :=
  codeSlice_at shardCode_ok (i := 414) (by kernel_rfl)

theorem code_4511 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4511]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8099],
          srcs := [PTX.Opnd.reg 8098, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 415) (by kernel_rfl)

theorem code_4512 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4512]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3759, some 3760], srcs := [PTX.Opnd.reg 8099] } } :=
  codeSlice_at shardCode_ok (i := 416) (by kernel_rfl)

theorem code_4513 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4513]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8100],
          srcs := [PTX.Opnd.reg 3462, PTX.Opnd.reg 3464] } } :=
  codeSlice_at shardCode_ok (i := 417) (by kernel_rfl)

theorem code_4514 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4514]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8101],
          srcs := [PTX.Opnd.reg 8100, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 418) (by kernel_rfl)

theorem code_4515 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4515]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3761, some 3762], srcs := [PTX.Opnd.reg 8101] } } :=
  codeSlice_at shardCode_ok (i := 419) (by kernel_rfl)

theorem code_4516 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4516]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8102],
          srcs := [PTX.Opnd.reg 3468, PTX.Opnd.reg 3470] } } :=
  codeSlice_at shardCode_ok (i := 420) (by kernel_rfl)

theorem code_4517 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4517]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8103],
          srcs := [PTX.Opnd.reg 8102, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 421) (by kernel_rfl)

theorem code_4518 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4518]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3763, some 3764], srcs := [PTX.Opnd.reg 8103] } } :=
  codeSlice_at shardCode_ok (i := 422) (by kernel_rfl)

theorem code_4519 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4519]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8104],
          srcs := [PTX.Opnd.reg 3474, PTX.Opnd.reg 3476] } } :=
  codeSlice_at shardCode_ok (i := 423) (by kernel_rfl)

theorem code_4520 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4520]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8105],
          srcs := [PTX.Opnd.reg 8104, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 424) (by kernel_rfl)

theorem code_4521 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4521]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3765, some 3766], srcs := [PTX.Opnd.reg 8105] } } :=
  codeSlice_at shardCode_ok (i := 425) (by kernel_rfl)

theorem code_4522 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4522]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8106],
          srcs := [PTX.Opnd.reg 3480, PTX.Opnd.reg 3482] } } :=
  codeSlice_at shardCode_ok (i := 426) (by kernel_rfl)

theorem code_4523 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4523]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8107],
          srcs := [PTX.Opnd.reg 8106, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 427) (by kernel_rfl)

theorem code_4524 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4524]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3767, some 3768], srcs := [PTX.Opnd.reg 8107] } } :=
  codeSlice_at shardCode_ok (i := 428) (by kernel_rfl)

theorem code_4525 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4525]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8108],
          srcs := [PTX.Opnd.reg 3486, PTX.Opnd.reg 3488] } } :=
  codeSlice_at shardCode_ok (i := 429) (by kernel_rfl)

theorem code_4526 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4526]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8109],
          srcs := [PTX.Opnd.reg 8108, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 430) (by kernel_rfl)

theorem code_4527 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4527]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3769, some 3770], srcs := [PTX.Opnd.reg 8109] } } :=
  codeSlice_at shardCode_ok (i := 431) (by kernel_rfl)

theorem code_4528 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4528]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8110],
          srcs := [PTX.Opnd.reg 3492, PTX.Opnd.reg 3494] } } :=
  codeSlice_at shardCode_ok (i := 432) (by kernel_rfl)

theorem code_4529 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4529]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8111],
          srcs := [PTX.Opnd.reg 8110, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 433) (by kernel_rfl)

theorem code_4530 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4530]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3771, some 3772], srcs := [PTX.Opnd.reg 8111] } } :=
  codeSlice_at shardCode_ok (i := 434) (by kernel_rfl)

theorem code_4531 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4531]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8112],
          srcs := [PTX.Opnd.reg 3498, PTX.Opnd.reg 3500] } } :=
  codeSlice_at shardCode_ok (i := 435) (by kernel_rfl)

theorem code_4532 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4532]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8113],
          srcs := [PTX.Opnd.reg 8112, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 436) (by kernel_rfl)

theorem code_4533 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4533]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3773, some 3774], srcs := [PTX.Opnd.reg 8113] } } :=
  codeSlice_at shardCode_ok (i := 437) (by kernel_rfl)

theorem code_4534 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4534]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8114],
          srcs := [PTX.Opnd.reg 3504, PTX.Opnd.reg 3506] } } :=
  codeSlice_at shardCode_ok (i := 438) (by kernel_rfl)

theorem code_4535 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4535]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8115],
          srcs := [PTX.Opnd.reg 8114, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 439) (by kernel_rfl)

theorem code_4536 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4536]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3775, some 3776], srcs := [PTX.Opnd.reg 8115] } } :=
  codeSlice_at shardCode_ok (i := 440) (by kernel_rfl)

theorem code_4537 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4537]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8116],
          srcs := [PTX.Opnd.reg 3510, PTX.Opnd.reg 3512] } } :=
  codeSlice_at shardCode_ok (i := 441) (by kernel_rfl)

theorem code_4538 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4538]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8117],
          srcs := [PTX.Opnd.reg 8116, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 442) (by kernel_rfl)

theorem code_4539 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4539]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3777, some 3778], srcs := [PTX.Opnd.reg 8117] } } :=
  codeSlice_at shardCode_ok (i := 443) (by kernel_rfl)

theorem code_4540 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4540]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8118],
          srcs := [PTX.Opnd.reg 3516, PTX.Opnd.reg 3518] } } :=
  codeSlice_at shardCode_ok (i := 444) (by kernel_rfl)

theorem code_4541 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4541]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8119],
          srcs := [PTX.Opnd.reg 8118, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 445) (by kernel_rfl)

theorem code_4542 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4542]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3779, some 3780], srcs := [PTX.Opnd.reg 8119] } } :=
  codeSlice_at shardCode_ok (i := 446) (by kernel_rfl)

theorem code_4543 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4543]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8120],
          srcs := [PTX.Opnd.reg 3522, PTX.Opnd.reg 3523] } } :=
  codeSlice_at shardCode_ok (i := 447) (by kernel_rfl)

theorem code_4544 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4544]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8121],
          srcs := [PTX.Opnd.reg 8120, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 448) (by kernel_rfl)

theorem code_4545 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4545]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3781, some 3782], srcs := [PTX.Opnd.reg 8121] } } :=
  codeSlice_at shardCode_ok (i := 449) (by kernel_rfl)

theorem code_4546 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4546]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8122],
          srcs := [PTX.Opnd.reg 3528, PTX.Opnd.reg 3530] } } :=
  codeSlice_at shardCode_ok (i := 450) (by kernel_rfl)

theorem code_4547 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4547]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8123],
          srcs := [PTX.Opnd.reg 8122, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 451) (by kernel_rfl)

theorem code_4548 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4548]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3783, some 3784], srcs := [PTX.Opnd.reg 8123] } } :=
  codeSlice_at shardCode_ok (i := 452) (by kernel_rfl)

theorem code_4549 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4549]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8124],
          srcs := [PTX.Opnd.reg 3534, PTX.Opnd.reg 3536] } } :=
  codeSlice_at shardCode_ok (i := 453) (by kernel_rfl)

theorem code_4550 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4550]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8125],
          srcs := [PTX.Opnd.reg 8124, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 454) (by kernel_rfl)

theorem code_4551 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4551]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3785, some 3786], srcs := [PTX.Opnd.reg 8125] } } :=
  codeSlice_at shardCode_ok (i := 455) (by kernel_rfl)

theorem code_4552 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4552]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8126],
          srcs := [PTX.Opnd.reg 3540, PTX.Opnd.reg 3542] } } :=
  codeSlice_at shardCode_ok (i := 456) (by kernel_rfl)

theorem code_4553 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4553]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8127],
          srcs := [PTX.Opnd.reg 8126, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 457) (by kernel_rfl)

theorem code_4554 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4554]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3787, some 3788], srcs := [PTX.Opnd.reg 8127] } } :=
  codeSlice_at shardCode_ok (i := 458) (by kernel_rfl)

theorem code_4555 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4555]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8128],
          srcs := [PTX.Opnd.reg 3546, PTX.Opnd.reg 3548] } } :=
  codeSlice_at shardCode_ok (i := 459) (by kernel_rfl)

theorem code_4556 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4556]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8129],
          srcs := [PTX.Opnd.reg 8128, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 460) (by kernel_rfl)

theorem code_4557 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4557]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3789, some 3790], srcs := [PTX.Opnd.reg 8129] } } :=
  codeSlice_at shardCode_ok (i := 461) (by kernel_rfl)

theorem code_4558 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4558]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8130],
          srcs := [PTX.Opnd.reg 3552, PTX.Opnd.reg 3554] } } :=
  codeSlice_at shardCode_ok (i := 462) (by kernel_rfl)

theorem code_4559 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4559]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8131],
          srcs := [PTX.Opnd.reg 8130, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 463) (by kernel_rfl)

theorem code_4560 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4560]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3791, some 3792], srcs := [PTX.Opnd.reg 8131] } } :=
  codeSlice_at shardCode_ok (i := 464) (by kernel_rfl)

theorem code_4561 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4561]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8132],
          srcs := [PTX.Opnd.reg 3558, PTX.Opnd.reg 3560] } } :=
  codeSlice_at shardCode_ok (i := 465) (by kernel_rfl)

theorem code_4562 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4562]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8133],
          srcs := [PTX.Opnd.reg 8132, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 466) (by kernel_rfl)

theorem code_4563 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4563]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3793, some 3794], srcs := [PTX.Opnd.reg 8133] } } :=
  codeSlice_at shardCode_ok (i := 467) (by kernel_rfl)

theorem code_4564 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4564]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8134],
          srcs := [PTX.Opnd.reg 3564, PTX.Opnd.reg 3566] } } :=
  codeSlice_at shardCode_ok (i := 468) (by kernel_rfl)

theorem code_4565 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4565]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8135],
          srcs := [PTX.Opnd.reg 8134, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 469) (by kernel_rfl)

theorem code_4566 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4566]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3795, some 3796], srcs := [PTX.Opnd.reg 8135] } } :=
  codeSlice_at shardCode_ok (i := 470) (by kernel_rfl)

theorem code_4567 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4567]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8136],
          srcs := [PTX.Opnd.reg 3570, PTX.Opnd.reg 3572] } } :=
  codeSlice_at shardCode_ok (i := 471) (by kernel_rfl)

theorem code_4568 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4568]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8137],
          srcs := [PTX.Opnd.reg 8136, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 472) (by kernel_rfl)

theorem code_4569 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4569]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3797, some 3798], srcs := [PTX.Opnd.reg 8137] } } :=
  codeSlice_at shardCode_ok (i := 473) (by kernel_rfl)

theorem code_4570 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4570]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8138],
          srcs := [PTX.Opnd.reg 3576, PTX.Opnd.reg 3578] } } :=
  codeSlice_at shardCode_ok (i := 474) (by kernel_rfl)

theorem code_4571 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4571]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8139],
          srcs := [PTX.Opnd.reg 8138, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 475) (by kernel_rfl)

theorem code_4572 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4572]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3799, some 3800], srcs := [PTX.Opnd.reg 8139] } } :=
  codeSlice_at shardCode_ok (i := 476) (by kernel_rfl)

theorem code_4573 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4573]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8140],
          srcs := [PTX.Opnd.reg 3582, PTX.Opnd.reg 3584] } } :=
  codeSlice_at shardCode_ok (i := 477) (by kernel_rfl)

theorem code_4574 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4574]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8141],
          srcs := [PTX.Opnd.reg 8140, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 478) (by kernel_rfl)

theorem code_4575 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4575]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3801, some 3802], srcs := [PTX.Opnd.reg 8141] } } :=
  codeSlice_at shardCode_ok (i := 479) (by kernel_rfl)

theorem code_4576 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4576]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8142],
          srcs := [PTX.Opnd.reg 3588, PTX.Opnd.reg 3590] } } :=
  codeSlice_at shardCode_ok (i := 480) (by kernel_rfl)

theorem code_4577 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4577]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8143],
          srcs := [PTX.Opnd.reg 8142, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 481) (by kernel_rfl)

theorem code_4578 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4578]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3803, some 3804], srcs := [PTX.Opnd.reg 8143] } } :=
  codeSlice_at shardCode_ok (i := 482) (by kernel_rfl)

theorem code_4579 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4579]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8144],
          srcs := [PTX.Opnd.reg 3594, PTX.Opnd.reg 3596] } } :=
  codeSlice_at shardCode_ok (i := 483) (by kernel_rfl)

theorem code_4580 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4580]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8145],
          srcs := [PTX.Opnd.reg 8144, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 484) (by kernel_rfl)

theorem code_4581 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4581]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3805, some 3806], srcs := [PTX.Opnd.reg 8145] } } :=
  codeSlice_at shardCode_ok (i := 485) (by kernel_rfl)

theorem code_4582 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4582]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8146],
          srcs := [PTX.Opnd.reg 3600, PTX.Opnd.reg 3602] } } :=
  codeSlice_at shardCode_ok (i := 486) (by kernel_rfl)

theorem code_4583 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4583]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8147],
          srcs := [PTX.Opnd.reg 8146, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 487) (by kernel_rfl)

theorem code_4584 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4584]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3807, some 3808], srcs := [PTX.Opnd.reg 8147] } } :=
  codeSlice_at shardCode_ok (i := 488) (by kernel_rfl)

theorem code_4585 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4585]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8148],
          srcs := [PTX.Opnd.reg 3606, PTX.Opnd.reg 3608] } } :=
  codeSlice_at shardCode_ok (i := 489) (by kernel_rfl)

theorem code_4586 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4586]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8149],
          srcs := [PTX.Opnd.reg 8148, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 490) (by kernel_rfl)

theorem code_4587 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4587]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3809, some 3810], srcs := [PTX.Opnd.reg 8149] } } :=
  codeSlice_at shardCode_ok (i := 491) (by kernel_rfl)

theorem code_4588 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4588]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8150],
          srcs := [PTX.Opnd.reg 3612, PTX.Opnd.reg 3614] } } :=
  codeSlice_at shardCode_ok (i := 492) (by kernel_rfl)

theorem code_4589 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4589]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8151],
          srcs := [PTX.Opnd.reg 8150, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 493) (by kernel_rfl)

theorem code_4590 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4590]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3811, some 3812], srcs := [PTX.Opnd.reg 8151] } } :=
  codeSlice_at shardCode_ok (i := 494) (by kernel_rfl)

theorem code_4591 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4591]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8152],
          srcs := [PTX.Opnd.reg 3618, PTX.Opnd.reg 3619] } } :=
  codeSlice_at shardCode_ok (i := 495) (by kernel_rfl)

theorem code_4592 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4592]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8153],
          srcs := [PTX.Opnd.reg 8152, PTX.Opnd.reg 8026, PTX.Opnd.reg 8024] } } :=
  codeSlice_at shardCode_ok (i := 496) (by kernel_rfl)

theorem code_4593 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4593]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3813, some 3814], srcs := [PTX.Opnd.reg 8153] } } :=
  codeSlice_at shardCode_ok (i := 497) (by kernel_rfl)

theorem code_4594 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4594]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1231], srcs := [PTX.Opnd.reg 3687] } } :=
  codeSlice_at shardCode_ok (i := 498) (by kernel_rfl)

theorem code_4595 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4595]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1232], srcs := [PTX.Opnd.reg 3688] } } :=
  codeSlice_at shardCode_ok (i := 499) (by kernel_rfl)

theorem code_4596 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4596]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1233], srcs := [PTX.Opnd.reg 3689] } } :=
  codeSlice_at shardCode_ok (i := 500) (by kernel_rfl)

theorem code_4597 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4597]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1234], srcs := [PTX.Opnd.reg 3690] } } :=
  codeSlice_at shardCode_ok (i := 501) (by kernel_rfl)

theorem code_4598 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4598]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1235], srcs := [PTX.Opnd.reg 3691] } } :=
  codeSlice_at shardCode_ok (i := 502) (by kernel_rfl)

theorem code_4599 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4599]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1236], srcs := [PTX.Opnd.reg 3692] } } :=
  codeSlice_at shardCode_ok (i := 503) (by kernel_rfl)

theorem code_4600 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4600]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1237], srcs := [PTX.Opnd.reg 3693] } } :=
  codeSlice_at shardCode_ok (i := 504) (by kernel_rfl)

theorem code_4601 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4601]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1238], srcs := [PTX.Opnd.reg 3694] } } :=
  codeSlice_at shardCode_ok (i := 505) (by kernel_rfl)

theorem code_4602 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4602]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1239], srcs := [PTX.Opnd.reg 3695] } } :=
  codeSlice_at shardCode_ok (i := 506) (by kernel_rfl)

theorem code_4603 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4603]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1240], srcs := [PTX.Opnd.reg 3696] } } :=
  codeSlice_at shardCode_ok (i := 507) (by kernel_rfl)

theorem code_4604 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4604]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1241], srcs := [PTX.Opnd.reg 3697] } } :=
  codeSlice_at shardCode_ok (i := 508) (by kernel_rfl)

theorem code_4605 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4605]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1242], srcs := [PTX.Opnd.reg 3698] } } :=
  codeSlice_at shardCode_ok (i := 509) (by kernel_rfl)

theorem code_4606 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4606]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1243], srcs := [PTX.Opnd.reg 3699] } } :=
  codeSlice_at shardCode_ok (i := 510) (by kernel_rfl)

theorem code_4607 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4607]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1244], srcs := [PTX.Opnd.reg 3700] } } :=
  codeSlice_at shardCode_ok (i := 511) (by kernel_rfl)

end PTX.Kernels.TmlFa4Fwd.Flow

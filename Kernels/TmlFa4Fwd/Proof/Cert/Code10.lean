-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Cert.Shard10

@[expose] public section

set_option linter.style.longLine false

namespace PTX.Kernels.TmlFa4Fwd.Flow
open PTX PTX.V5.Cert PTX.Kernels.TmlFa4Fwd.Proof.Shard10

theorem code_5120 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5120]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7375],
          srcs := [PTX.Opnd.reg 4054, PTX.Opnd.reg 4055] } } :=
  codeSlice_at shardCode_ok (i := 0) rfl

theorem code_5121 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5121]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7374],
          srcs := [PTX.Opnd.reg 4052, PTX.Opnd.reg 4053] } } :=
  codeSlice_at shardCode_ok (i := 1) rfl

theorem code_5122 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5122]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7373],
          srcs := [PTX.Opnd.reg 4050, PTX.Opnd.reg 4051] } } :=
  codeSlice_at shardCode_ok (i := 2) rfl

theorem code_5123 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5123]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7372],
          srcs := [PTX.Opnd.reg 4048, PTX.Opnd.reg 4049] } } :=
  codeSlice_at shardCode_ok (i := 3) rfl

theorem code_5124 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5124]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7371],
          srcs := [PTX.Opnd.reg 4046, PTX.Opnd.reg 4047] } } :=
  codeSlice_at shardCode_ok (i := 4) rfl

theorem code_5125 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5125]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7370],
          srcs := [PTX.Opnd.reg 4044, PTX.Opnd.reg 4045] } } :=
  codeSlice_at shardCode_ok (i := 5) rfl

theorem code_5126 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5126]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7369],
          srcs := [PTX.Opnd.reg 4042, PTX.Opnd.reg 4043] } } :=
  codeSlice_at shardCode_ok (i := 6) rfl

theorem code_5127 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5127]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7368],
          srcs := [PTX.Opnd.reg 4040, PTX.Opnd.reg 4041] } } :=
  codeSlice_at shardCode_ok (i := 7) rfl

theorem code_5128 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5128]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7367],
          srcs := [PTX.Opnd.reg 4038, PTX.Opnd.reg 4039] } } :=
  codeSlice_at shardCode_ok (i := 8) rfl

theorem code_5129 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5129]? = some
    { guard := none,
      op := PTX.Op.tcLd [4070, 4071, 4072, 4073, 4074, 4075, 4076, 4077, 4078, 4079, 4080, 4081,
          4082, 4083, 4084, 4085, 4086, 4087, 4088, 4089, 4090, 4091, 4092, 4093, 4094, 4095, 4096,
          4097, 4098, 4099, 4100, 4101] 3972 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 9) rfl

theorem code_5130 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5130]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7398],
          srcs := [PTX.Opnd.reg 4100, PTX.Opnd.reg 4101] } } :=
  codeSlice_at shardCode_ok (i := 10) rfl

theorem code_5131 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5131]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7397],
          srcs := [PTX.Opnd.reg 4098, PTX.Opnd.reg 4099] } } :=
  codeSlice_at shardCode_ok (i := 11) rfl

theorem code_5132 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5132]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7396],
          srcs := [PTX.Opnd.reg 4096, PTX.Opnd.reg 4097] } } :=
  codeSlice_at shardCode_ok (i := 12) rfl

theorem code_5133 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5133]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7395],
          srcs := [PTX.Opnd.reg 4094, PTX.Opnd.reg 4095] } } :=
  codeSlice_at shardCode_ok (i := 13) rfl

theorem code_5134 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5134]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7394],
          srcs := [PTX.Opnd.reg 4092, PTX.Opnd.reg 4093] } } :=
  codeSlice_at shardCode_ok (i := 14) rfl

theorem code_5135 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5135]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7393],
          srcs := [PTX.Opnd.reg 4090, PTX.Opnd.reg 4091] } } :=
  codeSlice_at shardCode_ok (i := 15) rfl

theorem code_5136 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5136]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7392],
          srcs := [PTX.Opnd.reg 4088, PTX.Opnd.reg 4089] } } :=
  codeSlice_at shardCode_ok (i := 16) rfl

theorem code_5137 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5137]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7391],
          srcs := [PTX.Opnd.reg 4086, PTX.Opnd.reg 4087] } } :=
  codeSlice_at shardCode_ok (i := 17) rfl

theorem code_5138 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5138]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7390],
          srcs := [PTX.Opnd.reg 4084, PTX.Opnd.reg 4085] } } :=
  codeSlice_at shardCode_ok (i := 18) rfl

theorem code_5139 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5139]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7389],
          srcs := [PTX.Opnd.reg 4082, PTX.Opnd.reg 4083] } } :=
  codeSlice_at shardCode_ok (i := 19) rfl

theorem code_5140 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5140]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7388],
          srcs := [PTX.Opnd.reg 4080, PTX.Opnd.reg 4081] } } :=
  codeSlice_at shardCode_ok (i := 20) rfl

theorem code_5141 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5141]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7387],
          srcs := [PTX.Opnd.reg 4078, PTX.Opnd.reg 4079] } } :=
  codeSlice_at shardCode_ok (i := 21) rfl

theorem code_5142 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5142]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7386],
          srcs := [PTX.Opnd.reg 4076, PTX.Opnd.reg 4077] } } :=
  codeSlice_at shardCode_ok (i := 22) rfl

theorem code_5143 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5143]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7385],
          srcs := [PTX.Opnd.reg 4074, PTX.Opnd.reg 4075] } } :=
  codeSlice_at shardCode_ok (i := 23) rfl

theorem code_5144 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5144]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7384],
          srcs := [PTX.Opnd.reg 4072, PTX.Opnd.reg 4073] } } :=
  codeSlice_at shardCode_ok (i := 24) rfl

theorem code_5145 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5145]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7383],
          srcs := [PTX.Opnd.reg 4070, PTX.Opnd.reg 4071] } } :=
  codeSlice_at shardCode_ok (i := 25) rfl

theorem code_5146 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5146]? = some
    { guard := none,
      op := PTX.Op.tcLd [4102, 4103, 4104, 4105, 4106, 4107, 4108, 4109, 4110, 4111, 4112, 4113,
          4114, 4115, 4116, 4117, 4118, 4119, 4120, 4121, 4122, 4123, 4124, 4125, 4126, 4127, 4128,
          4129, 4130, 4131, 4132, 4133] 3973 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 26) rfl

theorem code_5147 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5147]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7414],
          srcs := [PTX.Opnd.reg 4132, PTX.Opnd.reg 4133] } } :=
  codeSlice_at shardCode_ok (i := 27) rfl

theorem code_5148 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5148]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7413],
          srcs := [PTX.Opnd.reg 4130, PTX.Opnd.reg 4131] } } :=
  codeSlice_at shardCode_ok (i := 28) rfl

theorem code_5149 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5149]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7412],
          srcs := [PTX.Opnd.reg 4128, PTX.Opnd.reg 4129] } } :=
  codeSlice_at shardCode_ok (i := 29) rfl

theorem code_5150 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5150]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7411],
          srcs := [PTX.Opnd.reg 4126, PTX.Opnd.reg 4127] } } :=
  codeSlice_at shardCode_ok (i := 30) rfl

theorem code_5151 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5151]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7410],
          srcs := [PTX.Opnd.reg 4124, PTX.Opnd.reg 4125] } } :=
  codeSlice_at shardCode_ok (i := 31) rfl

theorem code_5152 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5152]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7409],
          srcs := [PTX.Opnd.reg 4122, PTX.Opnd.reg 4123] } } :=
  codeSlice_at shardCode_ok (i := 32) rfl

theorem code_5153 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5153]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7408],
          srcs := [PTX.Opnd.reg 4120, PTX.Opnd.reg 4121] } } :=
  codeSlice_at shardCode_ok (i := 33) rfl

theorem code_5154 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5154]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7407],
          srcs := [PTX.Opnd.reg 4118, PTX.Opnd.reg 4119] } } :=
  codeSlice_at shardCode_ok (i := 34) rfl

theorem code_5155 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5155]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7406],
          srcs := [PTX.Opnd.reg 4116, PTX.Opnd.reg 4117] } } :=
  codeSlice_at shardCode_ok (i := 35) rfl

theorem code_5156 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5156]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7405],
          srcs := [PTX.Opnd.reg 4114, PTX.Opnd.reg 4115] } } :=
  codeSlice_at shardCode_ok (i := 36) rfl

theorem code_5157 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5157]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7404],
          srcs := [PTX.Opnd.reg 4112, PTX.Opnd.reg 4113] } } :=
  codeSlice_at shardCode_ok (i := 37) rfl

theorem code_5158 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5158]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7403],
          srcs := [PTX.Opnd.reg 4110, PTX.Opnd.reg 4111] } } :=
  codeSlice_at shardCode_ok (i := 38) rfl

theorem code_5159 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5159]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7402],
          srcs := [PTX.Opnd.reg 4108, PTX.Opnd.reg 4109] } } :=
  codeSlice_at shardCode_ok (i := 39) rfl

theorem code_5160 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5160]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7401],
          srcs := [PTX.Opnd.reg 4106, PTX.Opnd.reg 4107] } } :=
  codeSlice_at shardCode_ok (i := 40) rfl

theorem code_5161 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5161]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7400],
          srcs := [PTX.Opnd.reg 4104, PTX.Opnd.reg 4105] } } :=
  codeSlice_at shardCode_ok (i := 41) rfl

theorem code_5162 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5162]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7399],
          srcs := [PTX.Opnd.reg 4102, PTX.Opnd.reg 4103] } } :=
  codeSlice_at shardCode_ok (i := 42) rfl

theorem code_5163 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5163]? = some
    { guard := none,
      op := PTX.Op.tcLd [4134, 4135, 4136, 4137, 4138, 4139, 4140, 4141, 4142, 4143, 4144, 4145,
          4146, 4147, 4148, 4149, 4150, 4151, 4152, 4153, 4154, 4155, 4156, 4157, 4158, 4159, 4160,
          4161, 4162, 4163, 4164, 4165] 3971 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 43) rfl

theorem code_5164 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5164]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7430],
          srcs := [PTX.Opnd.reg 4164, PTX.Opnd.reg 4165] } } :=
  codeSlice_at shardCode_ok (i := 44) rfl

theorem code_5165 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5165]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7429],
          srcs := [PTX.Opnd.reg 4162, PTX.Opnd.reg 4163] } } :=
  codeSlice_at shardCode_ok (i := 45) rfl

theorem code_5166 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5166]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7428],
          srcs := [PTX.Opnd.reg 4160, PTX.Opnd.reg 4161] } } :=
  codeSlice_at shardCode_ok (i := 46) rfl

theorem code_5167 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5167]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7427],
          srcs := [PTX.Opnd.reg 4158, PTX.Opnd.reg 4159] } } :=
  codeSlice_at shardCode_ok (i := 47) rfl

theorem code_5168 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5168]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7426],
          srcs := [PTX.Opnd.reg 4156, PTX.Opnd.reg 4157] } } :=
  codeSlice_at shardCode_ok (i := 48) rfl

theorem code_5169 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5169]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7425],
          srcs := [PTX.Opnd.reg 4154, PTX.Opnd.reg 4155] } } :=
  codeSlice_at shardCode_ok (i := 49) rfl

theorem code_5170 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5170]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7424],
          srcs := [PTX.Opnd.reg 4152, PTX.Opnd.reg 4153] } } :=
  codeSlice_at shardCode_ok (i := 50) rfl

theorem code_5171 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5171]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7423],
          srcs := [PTX.Opnd.reg 4150, PTX.Opnd.reg 4151] } } :=
  codeSlice_at shardCode_ok (i := 51) rfl

theorem code_5172 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5172]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7422],
          srcs := [PTX.Opnd.reg 4148, PTX.Opnd.reg 4149] } } :=
  codeSlice_at shardCode_ok (i := 52) rfl

theorem code_5173 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5173]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7421],
          srcs := [PTX.Opnd.reg 4146, PTX.Opnd.reg 4147] } } :=
  codeSlice_at shardCode_ok (i := 53) rfl

theorem code_5174 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5174]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7420],
          srcs := [PTX.Opnd.reg 4144, PTX.Opnd.reg 4145] } } :=
  codeSlice_at shardCode_ok (i := 54) rfl

theorem code_5175 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5175]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7419],
          srcs := [PTX.Opnd.reg 4142, PTX.Opnd.reg 4143] } } :=
  codeSlice_at shardCode_ok (i := 55) rfl

theorem code_5176 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5176]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7418],
          srcs := [PTX.Opnd.reg 4140, PTX.Opnd.reg 4141] } } :=
  codeSlice_at shardCode_ok (i := 56) rfl

theorem code_5177 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5177]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7417],
          srcs := [PTX.Opnd.reg 4138, PTX.Opnd.reg 4139] } } :=
  codeSlice_at shardCode_ok (i := 57) rfl

theorem code_5178 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5178]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7416],
          srcs := [PTX.Opnd.reg 4136, PTX.Opnd.reg 4137] } } :=
  codeSlice_at shardCode_ok (i := 58) rfl

theorem code_5179 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5179]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7415],
          srcs := [PTX.Opnd.reg 4134, PTX.Opnd.reg 4135] } } :=
  codeSlice_at shardCode_ok (i := 59) rfl

theorem code_5180 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5180]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3965], srcs := [PTX.Opnd.reg 4037, PTX.Opnd.imm 320] } } :=
  codeSlice_at shardCode_ok (i := 60) rfl

theorem code_5181 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5181]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9755 3965 0 (PTX.Opnd.reg 7250) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 61) rfl

theorem code_5182 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5182]? = some
    { guard := some (9755, false), op := PTX.Op.bra 5184 true } :=
  codeSlice_at shardCode_ok (i := 62) rfl

theorem code_5183 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5183]? = some
    { guard := none, op := PTX.Op.bra 5181 true } :=
  codeSlice_at shardCode_ok (i := 63) rfl

theorem code_5184 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5184]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 4166], srcs := [PTX.Opnd.reg 3976, PTX.Opnd.imm 166912] } } :=
  codeSlice_at shardCode_ok (i := 64) rfl

theorem code_5185 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5185]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 4167], srcs := [PTX.Opnd.reg 4166, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 65) rfl

theorem code_5186 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5186]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4168], srcs := [PTX.Opnd.reg 4167, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 66) rfl

theorem code_5187 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5187]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4169], srcs := [PTX.Opnd.reg 4168, PTX.Opnd.reg 4166] } } :=
  codeSlice_at shardCode_ok (i := 67) rfl

theorem code_5188 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5188]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 4170], srcs := [PTX.Opnd.reg 4169, PTX.Opnd.reg 3977] } } :=
  codeSlice_at shardCode_ok (i := 68) rfl

theorem code_5189 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5189]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4170 32, off := 0 },
          dsts := [some 4171, some 4172, some 4173, some 4174], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 69) rfl

theorem code_5190 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5190]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 915, some 914], srcs := [PTX.Opnd.reg 4174] } } :=
  codeSlice_at shardCode_ok (i := 70) rfl

theorem code_5191 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5191]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 917, some 916], srcs := [PTX.Opnd.reg 4173] } } :=
  codeSlice_at shardCode_ok (i := 71) rfl

theorem code_5192 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5192]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 919, some 918], srcs := [PTX.Opnd.reg 4172] } } :=
  codeSlice_at shardCode_ok (i := 72) rfl

theorem code_5193 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5193]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 921, some 920], srcs := [PTX.Opnd.reg 4171] } } :=
  codeSlice_at shardCode_ok (i := 73) rfl

theorem code_5194 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5194]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4034 32, off := 0 },
          dsts := [some 4175, some 4176, some 4177, some 4178], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 74) rfl

theorem code_5195 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5195]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 923, some 922], srcs := [PTX.Opnd.reg 4178] } } :=
  codeSlice_at shardCode_ok (i := 75) rfl

theorem code_5196 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5196]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 925, some 924], srcs := [PTX.Opnd.reg 4177] } } :=
  codeSlice_at shardCode_ok (i := 76) rfl

theorem code_5197 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5197]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 927, some 926], srcs := [PTX.Opnd.reg 4176] } } :=
  codeSlice_at shardCode_ok (i := 77) rfl

theorem code_5198 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5198]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 929, some 928], srcs := [PTX.Opnd.reg 4175] } } :=
  codeSlice_at shardCode_ok (i := 78) rfl

theorem code_5199 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5199]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4030 32, off := 0 },
          dsts := [some 4179, some 4180, some 4181, some 4182], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 79) rfl

theorem code_5200 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5200]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 931, some 930], srcs := [PTX.Opnd.reg 4182] } } :=
  codeSlice_at shardCode_ok (i := 80) rfl

theorem code_5201 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5201]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 933, some 932], srcs := [PTX.Opnd.reg 4181] } } :=
  codeSlice_at shardCode_ok (i := 81) rfl

theorem code_5202 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5202]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 935, some 934], srcs := [PTX.Opnd.reg 4180] } } :=
  codeSlice_at shardCode_ok (i := 82) rfl

theorem code_5203 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5203]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 937, some 936], srcs := [PTX.Opnd.reg 4179] } } :=
  codeSlice_at shardCode_ok (i := 83) rfl

theorem code_5204 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5204]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4026 32, off := 0 },
          dsts := [some 4183, some 4184, some 4185, some 4186], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 84) rfl

theorem code_5205 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5205]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 939, some 938], srcs := [PTX.Opnd.reg 4186] } } :=
  codeSlice_at shardCode_ok (i := 85) rfl

theorem code_5206 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5206]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 941, some 940], srcs := [PTX.Opnd.reg 4185] } } :=
  codeSlice_at shardCode_ok (i := 86) rfl

theorem code_5207 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5207]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 943, some 942], srcs := [PTX.Opnd.reg 4184] } } :=
  codeSlice_at shardCode_ok (i := 87) rfl

theorem code_5208 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5208]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 945, some 944], srcs := [PTX.Opnd.reg 4183] } } :=
  codeSlice_at shardCode_ok (i := 88) rfl

theorem code_5209 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5209]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4022 32, off := 0 },
          dsts := [some 4187, some 4188, some 4189, some 4190], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 89) rfl

theorem code_5210 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5210]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 947, some 946], srcs := [PTX.Opnd.reg 4190] } } :=
  codeSlice_at shardCode_ok (i := 90) rfl

theorem code_5211 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5211]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 949, some 948], srcs := [PTX.Opnd.reg 4189] } } :=
  codeSlice_at shardCode_ok (i := 91) rfl

theorem code_5212 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5212]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 951, some 950], srcs := [PTX.Opnd.reg 4188] } } :=
  codeSlice_at shardCode_ok (i := 92) rfl

theorem code_5213 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5213]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 953, some 952], srcs := [PTX.Opnd.reg 4187] } } :=
  codeSlice_at shardCode_ok (i := 93) rfl

theorem code_5214 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5214]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4018 32, off := 0 },
          dsts := [some 4191, some 4192, some 4193, some 4194], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 94) rfl

theorem code_5215 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5215]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 955, some 954], srcs := [PTX.Opnd.reg 4194] } } :=
  codeSlice_at shardCode_ok (i := 95) rfl

theorem code_5216 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5216]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 957, some 956], srcs := [PTX.Opnd.reg 4193] } } :=
  codeSlice_at shardCode_ok (i := 96) rfl

theorem code_5217 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5217]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 959, some 958], srcs := [PTX.Opnd.reg 4192] } } :=
  codeSlice_at shardCode_ok (i := 97) rfl

theorem code_5218 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5218]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 961, some 960], srcs := [PTX.Opnd.reg 4191] } } :=
  codeSlice_at shardCode_ok (i := 98) rfl

theorem code_5219 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5219]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4014 32, off := 0 },
          dsts := [some 4195, some 4196, some 4197, some 4198], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 99) rfl

theorem code_5220 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5220]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 963, some 962], srcs := [PTX.Opnd.reg 4198] } } :=
  codeSlice_at shardCode_ok (i := 100) rfl

theorem code_5221 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5221]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 965, some 964], srcs := [PTX.Opnd.reg 4197] } } :=
  codeSlice_at shardCode_ok (i := 101) rfl

theorem code_5222 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5222]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 967, some 966], srcs := [PTX.Opnd.reg 4196] } } :=
  codeSlice_at shardCode_ok (i := 102) rfl

theorem code_5223 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5223]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 969, some 968], srcs := [PTX.Opnd.reg 4195] } } :=
  codeSlice_at shardCode_ok (i := 103) rfl

theorem code_5224 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5224]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4010 32, off := 0 },
          dsts := [some 4199, some 4200, some 4201, some 4202], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 104) rfl

theorem code_5225 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5225]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 971, some 970], srcs := [PTX.Opnd.reg 4202] } } :=
  codeSlice_at shardCode_ok (i := 105) rfl

theorem code_5226 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5226]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 973, some 972], srcs := [PTX.Opnd.reg 4201] } } :=
  codeSlice_at shardCode_ok (i := 106) rfl

theorem code_5227 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5227]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 975, some 974], srcs := [PTX.Opnd.reg 4200] } } :=
  codeSlice_at shardCode_ok (i := 107) rfl

theorem code_5228 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5228]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 977, some 976], srcs := [PTX.Opnd.reg 4199] } } :=
  codeSlice_at shardCode_ok (i := 108) rfl

theorem code_5229 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5229]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4170 32, off := 16384 },
          dsts := [some 4203, some 4204, some 4205, some 4206], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 109) rfl

theorem code_5230 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5230]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 979, some 978], srcs := [PTX.Opnd.reg 4206] } } :=
  codeSlice_at shardCode_ok (i := 110) rfl

theorem code_5231 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5231]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 981, some 980], srcs := [PTX.Opnd.reg 4205] } } :=
  codeSlice_at shardCode_ok (i := 111) rfl

theorem code_5232 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5232]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 983, some 982], srcs := [PTX.Opnd.reg 4204] } } :=
  codeSlice_at shardCode_ok (i := 112) rfl

theorem code_5233 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5233]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 985, some 984], srcs := [PTX.Opnd.reg 4203] } } :=
  codeSlice_at shardCode_ok (i := 113) rfl

theorem code_5234 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5234]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4006 32, off := 0 },
          dsts := [some 4207, some 4208, some 4209, some 4210], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 114) rfl

theorem code_5235 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5235]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 987, some 986], srcs := [PTX.Opnd.reg 4210] } } :=
  codeSlice_at shardCode_ok (i := 115) rfl

theorem code_5236 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5236]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 989, some 988], srcs := [PTX.Opnd.reg 4209] } } :=
  codeSlice_at shardCode_ok (i := 116) rfl

theorem code_5237 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5237]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 991, some 990], srcs := [PTX.Opnd.reg 4208] } } :=
  codeSlice_at shardCode_ok (i := 117) rfl

theorem code_5238 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5238]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 993, some 992], srcs := [PTX.Opnd.reg 4207] } } :=
  codeSlice_at shardCode_ok (i := 118) rfl

theorem code_5239 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5239]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 4002 32, off := 0 },
          dsts := [some 4211, some 4212, some 4213, some 4214], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 119) rfl

theorem code_5240 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5240]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 995, some 994], srcs := [PTX.Opnd.reg 4214] } } :=
  codeSlice_at shardCode_ok (i := 120) rfl

theorem code_5241 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5241]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 997, some 996], srcs := [PTX.Opnd.reg 4213] } } :=
  codeSlice_at shardCode_ok (i := 121) rfl

theorem code_5242 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5242]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 999, some 998], srcs := [PTX.Opnd.reg 4212] } } :=
  codeSlice_at shardCode_ok (i := 122) rfl

theorem code_5243 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5243]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1001, some 1000], srcs := [PTX.Opnd.reg 4211] } } :=
  codeSlice_at shardCode_ok (i := 123) rfl

theorem code_5244 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5244]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 3998 32, off := 0 },
          dsts := [some 4215, some 4216, some 4217, some 4218], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 124) rfl

theorem code_5245 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5245]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1003, some 1002], srcs := [PTX.Opnd.reg 4218] } } :=
  codeSlice_at shardCode_ok (i := 125) rfl

theorem code_5246 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5246]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1005, some 1004], srcs := [PTX.Opnd.reg 4217] } } :=
  codeSlice_at shardCode_ok (i := 126) rfl

theorem code_5247 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5247]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1007, some 1006], srcs := [PTX.Opnd.reg 4216] } } :=
  codeSlice_at shardCode_ok (i := 127) rfl

theorem code_5248 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5248]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1009, some 1008], srcs := [PTX.Opnd.reg 4215] } } :=
  codeSlice_at shardCode_ok (i := 128) rfl

theorem code_5249 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5249]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 3994 32, off := 0 },
          dsts := [some 4219, some 4220, some 4221, some 4222], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 129) rfl

theorem code_5250 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5250]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1011, some 1010], srcs := [PTX.Opnd.reg 4222] } } :=
  codeSlice_at shardCode_ok (i := 130) rfl

theorem code_5251 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5251]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1013, some 1012], srcs := [PTX.Opnd.reg 4221] } } :=
  codeSlice_at shardCode_ok (i := 131) rfl

theorem code_5252 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5252]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1015, some 1014], srcs := [PTX.Opnd.reg 4220] } } :=
  codeSlice_at shardCode_ok (i := 132) rfl

theorem code_5253 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5253]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1017, some 1016], srcs := [PTX.Opnd.reg 4219] } } :=
  codeSlice_at shardCode_ok (i := 133) rfl

theorem code_5254 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5254]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 3990 32, off := 0 },
          dsts := [some 4223, some 4224, some 4225, some 4226], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 134) rfl

theorem code_5255 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5255]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1019, some 1018], srcs := [PTX.Opnd.reg 4226] } } :=
  codeSlice_at shardCode_ok (i := 135) rfl

theorem code_5256 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5256]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1021, some 1020], srcs := [PTX.Opnd.reg 4225] } } :=
  codeSlice_at shardCode_ok (i := 136) rfl

theorem code_5257 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5257]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1023, some 1022], srcs := [PTX.Opnd.reg 4224] } } :=
  codeSlice_at shardCode_ok (i := 137) rfl

theorem code_5258 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5258]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1025, some 1024], srcs := [PTX.Opnd.reg 4223] } } :=
  codeSlice_at shardCode_ok (i := 138) rfl

theorem code_5259 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5259]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 3986 32, off := 0 },
          dsts := [some 4227, some 4228, some 4229, some 4230], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 139) rfl

theorem code_5260 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5260]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1027, some 1026], srcs := [PTX.Opnd.reg 4230] } } :=
  codeSlice_at shardCode_ok (i := 140) rfl

theorem code_5261 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5261]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1029, some 1028], srcs := [PTX.Opnd.reg 4229] } } :=
  codeSlice_at shardCode_ok (i := 141) rfl

theorem code_5262 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5262]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1031, some 1030], srcs := [PTX.Opnd.reg 4228] } } :=
  codeSlice_at shardCode_ok (i := 142) rfl

theorem code_5263 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5263]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1033, some 1032], srcs := [PTX.Opnd.reg 4227] } } :=
  codeSlice_at shardCode_ok (i := 143) rfl

theorem code_5264 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5264]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 3982 32, off := 0 },
          dsts := [some 4231, some 4232, some 4233, some 4234], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 144) rfl

theorem code_5265 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5265]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1035, some 1034], srcs := [PTX.Opnd.reg 4234] } } :=
  codeSlice_at shardCode_ok (i := 145) rfl

theorem code_5266 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5266]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1037, some 1036], srcs := [PTX.Opnd.reg 4233] } } :=
  codeSlice_at shardCode_ok (i := 146) rfl

theorem code_5267 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5267]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1039, some 1038], srcs := [PTX.Opnd.reg 4232] } } :=
  codeSlice_at shardCode_ok (i := 147) rfl

theorem code_5268 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5268]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
          dsts := [some 1041, some 1040], srcs := [PTX.Opnd.reg 4231] } } :=
  codeSlice_at shardCode_ok (i := 148) rfl

theorem code_5269 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5269]? = some
    { guard := none,
      op := PTX.Op.fence (PTX.FenceInstr.proxy
          (PTX.ProxyFence.async (some (PTX.StateSpace.shared (PTX.SharedWindow.cta)))) none
          none) } :=
  codeSlice_at shardCode_ok (i := 149) rfl

theorem code_5270 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5270]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 4235],
          srcs := [PTX.Opnd.imm 12, PTX.Opnd.imm 11, PTX.Opnd.reg 631] } } :=
  codeSlice_at shardCode_ok (i := 150) rfl

theorem code_5271 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5271]? = some
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.reg 4235) (PTX.Opnd.imm 128) true } :=
  codeSlice_at shardCode_ok (i := 151) rfl

theorem code_5272 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5272]? = some
    { guard := some (632, false), op := PTX.Op.bra 5279 false } :=
  codeSlice_at shardCode_ok (i := 152) rfl

theorem code_5273 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5273]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 633], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 153) rfl

theorem code_5274 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5274]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 1051],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 633] } } :=
  codeSlice_at shardCode_ok (i := 154) rfl

theorem code_5275 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5275]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 16,
          sat := false, dsts := [some 4236], srcs := [PTX.Opnd.reg 1051, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 155) rfl

theorem code_5276 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5276]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 4237], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 4236] } } :=
  codeSlice_at shardCode_ok (i := 156) rfl

theorem code_5277 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5277]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 4238],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 157) rfl

theorem code_5278 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5278]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 4237 336 (PTX.Opnd.imm 0) (PTX.Opnd.reg 4238) false true
        (PTX.MbarScope.cta) (some 8315) } :=
  codeSlice_at shardCode_ok (i := 158) rfl

theorem code_5279 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5279]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4239, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 921] } } :=
  codeSlice_at shardCode_ok (i := 159) rfl

theorem code_5280 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5280]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4240, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 920] } } :=
  codeSlice_at shardCode_ok (i := 160) rfl

theorem code_5281 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5281]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8316],
          srcs := [PTX.Opnd.reg 4239, PTX.Opnd.reg 4240] } } :=
  codeSlice_at shardCode_ok (i := 161) rfl

theorem code_5282 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5282]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8317],
          srcs := [PTX.Opnd.reg 8316, PTX.Opnd.reg 7896, PTX.Opnd.reg 7367] } } :=
  codeSlice_at shardCode_ok (i := 162) rfl

theorem code_5283 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5283]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4241, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 919] } } :=
  codeSlice_at shardCode_ok (i := 163) rfl

theorem code_5284 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5284]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4242, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 918] } } :=
  codeSlice_at shardCode_ok (i := 164) rfl

theorem code_5285 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5285]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8318],
          srcs := [PTX.Opnd.reg 4241, PTX.Opnd.reg 4242] } } :=
  codeSlice_at shardCode_ok (i := 165) rfl

theorem code_5286 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5286]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8319],
          srcs := [PTX.Opnd.reg 8318, PTX.Opnd.reg 7896, PTX.Opnd.reg 7368] } } :=
  codeSlice_at shardCode_ok (i := 166) rfl

theorem code_5287 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5287]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4243, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 917] } } :=
  codeSlice_at shardCode_ok (i := 167) rfl

theorem code_5288 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5288]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4244, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 916] } } :=
  codeSlice_at shardCode_ok (i := 168) rfl

theorem code_5289 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5289]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8320],
          srcs := [PTX.Opnd.reg 4243, PTX.Opnd.reg 4244] } } :=
  codeSlice_at shardCode_ok (i := 169) rfl

theorem code_5290 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5290]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8321],
          srcs := [PTX.Opnd.reg 8320, PTX.Opnd.reg 7896, PTX.Opnd.reg 7369] } } :=
  codeSlice_at shardCode_ok (i := 170) rfl

theorem code_5291 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5291]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4245, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 915] } } :=
  codeSlice_at shardCode_ok (i := 171) rfl

theorem code_5292 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5292]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4246, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 914] } } :=
  codeSlice_at shardCode_ok (i := 172) rfl

theorem code_5293 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5293]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8322],
          srcs := [PTX.Opnd.reg 4245, PTX.Opnd.reg 4246] } } :=
  codeSlice_at shardCode_ok (i := 173) rfl

theorem code_5294 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5294]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8323],
          srcs := [PTX.Opnd.reg 8322, PTX.Opnd.reg 7896, PTX.Opnd.reg 7370] } } :=
  codeSlice_at shardCode_ok (i := 174) rfl

theorem code_5295 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5295]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4247, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 929] } } :=
  codeSlice_at shardCode_ok (i := 175) rfl

theorem code_5296 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5296]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4248, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 928] } } :=
  codeSlice_at shardCode_ok (i := 176) rfl

theorem code_5297 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5297]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8324],
          srcs := [PTX.Opnd.reg 4247, PTX.Opnd.reg 4248] } } :=
  codeSlice_at shardCode_ok (i := 177) rfl

theorem code_5298 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5298]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8325],
          srcs := [PTX.Opnd.reg 8324, PTX.Opnd.reg 7896, PTX.Opnd.reg 7371] } } :=
  codeSlice_at shardCode_ok (i := 178) rfl

theorem code_5299 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5299]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4249, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 927] } } :=
  codeSlice_at shardCode_ok (i := 179) rfl

theorem code_5300 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5300]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4250, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 926] } } :=
  codeSlice_at shardCode_ok (i := 180) rfl

theorem code_5301 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5301]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8326],
          srcs := [PTX.Opnd.reg 4249, PTX.Opnd.reg 4250] } } :=
  codeSlice_at shardCode_ok (i := 181) rfl

theorem code_5302 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5302]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8327],
          srcs := [PTX.Opnd.reg 8326, PTX.Opnd.reg 7896, PTX.Opnd.reg 7372] } } :=
  codeSlice_at shardCode_ok (i := 182) rfl

theorem code_5303 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5303]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4251, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 925] } } :=
  codeSlice_at shardCode_ok (i := 183) rfl

theorem code_5304 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5304]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4252, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 924] } } :=
  codeSlice_at shardCode_ok (i := 184) rfl

theorem code_5305 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5305]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8328],
          srcs := [PTX.Opnd.reg 4251, PTX.Opnd.reg 4252] } } :=
  codeSlice_at shardCode_ok (i := 185) rfl

theorem code_5306 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5306]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8329],
          srcs := [PTX.Opnd.reg 8328, PTX.Opnd.reg 7896, PTX.Opnd.reg 7373] } } :=
  codeSlice_at shardCode_ok (i := 186) rfl

theorem code_5307 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5307]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4253, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 923] } } :=
  codeSlice_at shardCode_ok (i := 187) rfl

theorem code_5308 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5308]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4254, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 922] } } :=
  codeSlice_at shardCode_ok (i := 188) rfl

theorem code_5309 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5309]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8330],
          srcs := [PTX.Opnd.reg 4253, PTX.Opnd.reg 4254] } } :=
  codeSlice_at shardCode_ok (i := 189) rfl

theorem code_5310 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5310]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8331],
          srcs := [PTX.Opnd.reg 8330, PTX.Opnd.reg 7896, PTX.Opnd.reg 7374] } } :=
  codeSlice_at shardCode_ok (i := 190) rfl

theorem code_5311 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5311]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4255, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 937] } } :=
  codeSlice_at shardCode_ok (i := 191) rfl

theorem code_5312 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5312]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4256, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 936] } } :=
  codeSlice_at shardCode_ok (i := 192) rfl

theorem code_5313 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5313]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8332],
          srcs := [PTX.Opnd.reg 4255, PTX.Opnd.reg 4256] } } :=
  codeSlice_at shardCode_ok (i := 193) rfl

theorem code_5314 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5314]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8333],
          srcs := [PTX.Opnd.reg 8332, PTX.Opnd.reg 7896, PTX.Opnd.reg 7375] } } :=
  codeSlice_at shardCode_ok (i := 194) rfl

theorem code_5315 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5315]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4257, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 935] } } :=
  codeSlice_at shardCode_ok (i := 195) rfl

theorem code_5316 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5316]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4258, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 934] } } :=
  codeSlice_at shardCode_ok (i := 196) rfl

theorem code_5317 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5317]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8334],
          srcs := [PTX.Opnd.reg 4257, PTX.Opnd.reg 4258] } } :=
  codeSlice_at shardCode_ok (i := 197) rfl

theorem code_5318 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5318]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8335],
          srcs := [PTX.Opnd.reg 8334, PTX.Opnd.reg 7896, PTX.Opnd.reg 7376] } } :=
  codeSlice_at shardCode_ok (i := 198) rfl

theorem code_5319 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5319]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4259, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 933] } } :=
  codeSlice_at shardCode_ok (i := 199) rfl

theorem code_5320 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5320]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4260, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 932] } } :=
  codeSlice_at shardCode_ok (i := 200) rfl

theorem code_5321 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5321]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8336],
          srcs := [PTX.Opnd.reg 4259, PTX.Opnd.reg 4260] } } :=
  codeSlice_at shardCode_ok (i := 201) rfl

theorem code_5322 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5322]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8337],
          srcs := [PTX.Opnd.reg 8336, PTX.Opnd.reg 7896, PTX.Opnd.reg 7377] } } :=
  codeSlice_at shardCode_ok (i := 202) rfl

theorem code_5323 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5323]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4261, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 931] } } :=
  codeSlice_at shardCode_ok (i := 203) rfl

theorem code_5324 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5324]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4262, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 930] } } :=
  codeSlice_at shardCode_ok (i := 204) rfl

theorem code_5325 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5325]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8338],
          srcs := [PTX.Opnd.reg 4261, PTX.Opnd.reg 4262] } } :=
  codeSlice_at shardCode_ok (i := 205) rfl

theorem code_5326 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5326]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8339],
          srcs := [PTX.Opnd.reg 8338, PTX.Opnd.reg 7896, PTX.Opnd.reg 7378] } } :=
  codeSlice_at shardCode_ok (i := 206) rfl

theorem code_5327 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5327]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4263, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 945] } } :=
  codeSlice_at shardCode_ok (i := 207) rfl

theorem code_5328 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5328]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4264, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 944] } } :=
  codeSlice_at shardCode_ok (i := 208) rfl

theorem code_5329 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5329]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8340],
          srcs := [PTX.Opnd.reg 4263, PTX.Opnd.reg 4264] } } :=
  codeSlice_at shardCode_ok (i := 209) rfl

theorem code_5330 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5330]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8341],
          srcs := [PTX.Opnd.reg 8340, PTX.Opnd.reg 7896, PTX.Opnd.reg 7379] } } :=
  codeSlice_at shardCode_ok (i := 210) rfl

theorem code_5331 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5331]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4265, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 943] } } :=
  codeSlice_at shardCode_ok (i := 211) rfl

theorem code_5332 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5332]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4266, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 942] } } :=
  codeSlice_at shardCode_ok (i := 212) rfl

theorem code_5333 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5333]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8342],
          srcs := [PTX.Opnd.reg 4265, PTX.Opnd.reg 4266] } } :=
  codeSlice_at shardCode_ok (i := 213) rfl

theorem code_5334 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5334]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8343],
          srcs := [PTX.Opnd.reg 8342, PTX.Opnd.reg 7896, PTX.Opnd.reg 7380] } } :=
  codeSlice_at shardCode_ok (i := 214) rfl

theorem code_5335 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5335]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4267, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 941] } } :=
  codeSlice_at shardCode_ok (i := 215) rfl

theorem code_5336 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5336]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4268, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 940] } } :=
  codeSlice_at shardCode_ok (i := 216) rfl

theorem code_5337 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5337]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8344],
          srcs := [PTX.Opnd.reg 4267, PTX.Opnd.reg 4268] } } :=
  codeSlice_at shardCode_ok (i := 217) rfl

theorem code_5338 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5338]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8345],
          srcs := [PTX.Opnd.reg 8344, PTX.Opnd.reg 7896, PTX.Opnd.reg 7381] } } :=
  codeSlice_at shardCode_ok (i := 218) rfl

theorem code_5339 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5339]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4269, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 939] } } :=
  codeSlice_at shardCode_ok (i := 219) rfl

theorem code_5340 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5340]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4270, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 938] } } :=
  codeSlice_at shardCode_ok (i := 220) rfl

theorem code_5341 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5341]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8346],
          srcs := [PTX.Opnd.reg 4269, PTX.Opnd.reg 4270] } } :=
  codeSlice_at shardCode_ok (i := 221) rfl

theorem code_5342 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5342]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8347],
          srcs := [PTX.Opnd.reg 8346, PTX.Opnd.reg 7896, PTX.Opnd.reg 7382] } } :=
  codeSlice_at shardCode_ok (i := 222) rfl

theorem code_5343 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5343]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4271, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 953] } } :=
  codeSlice_at shardCode_ok (i := 223) rfl

theorem code_5344 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5344]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4272, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 952] } } :=
  codeSlice_at shardCode_ok (i := 224) rfl

theorem code_5345 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5345]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8348],
          srcs := [PTX.Opnd.reg 4271, PTX.Opnd.reg 4272] } } :=
  codeSlice_at shardCode_ok (i := 225) rfl

theorem code_5346 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5346]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8349],
          srcs := [PTX.Opnd.reg 8348, PTX.Opnd.reg 7896, PTX.Opnd.reg 7383] } } :=
  codeSlice_at shardCode_ok (i := 226) rfl

theorem code_5347 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5347]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4273, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 951] } } :=
  codeSlice_at shardCode_ok (i := 227) rfl

theorem code_5348 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5348]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4274, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 950] } } :=
  codeSlice_at shardCode_ok (i := 228) rfl

theorem code_5349 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5349]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8350],
          srcs := [PTX.Opnd.reg 4273, PTX.Opnd.reg 4274] } } :=
  codeSlice_at shardCode_ok (i := 229) rfl

theorem code_5350 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5350]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8351],
          srcs := [PTX.Opnd.reg 8350, PTX.Opnd.reg 7896, PTX.Opnd.reg 7384] } } :=
  codeSlice_at shardCode_ok (i := 230) rfl

theorem code_5351 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5351]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4275, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 949] } } :=
  codeSlice_at shardCode_ok (i := 231) rfl

theorem code_5352 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5352]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4276, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 948] } } :=
  codeSlice_at shardCode_ok (i := 232) rfl

theorem code_5353 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5353]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8352],
          srcs := [PTX.Opnd.reg 4275, PTX.Opnd.reg 4276] } } :=
  codeSlice_at shardCode_ok (i := 233) rfl

theorem code_5354 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5354]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8353],
          srcs := [PTX.Opnd.reg 8352, PTX.Opnd.reg 7896, PTX.Opnd.reg 7385] } } :=
  codeSlice_at shardCode_ok (i := 234) rfl

theorem code_5355 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5355]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4277, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 947] } } :=
  codeSlice_at shardCode_ok (i := 235) rfl

theorem code_5356 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5356]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4278, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 946] } } :=
  codeSlice_at shardCode_ok (i := 236) rfl

theorem code_5357 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5357]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8354],
          srcs := [PTX.Opnd.reg 4277, PTX.Opnd.reg 4278] } } :=
  codeSlice_at shardCode_ok (i := 237) rfl

theorem code_5358 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5358]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8355],
          srcs := [PTX.Opnd.reg 8354, PTX.Opnd.reg 7896, PTX.Opnd.reg 7386] } } :=
  codeSlice_at shardCode_ok (i := 238) rfl

theorem code_5359 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5359]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4279, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 961] } } :=
  codeSlice_at shardCode_ok (i := 239) rfl

theorem code_5360 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5360]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4280, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 960] } } :=
  codeSlice_at shardCode_ok (i := 240) rfl

theorem code_5361 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5361]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8356],
          srcs := [PTX.Opnd.reg 4279, PTX.Opnd.reg 4280] } } :=
  codeSlice_at shardCode_ok (i := 241) rfl

theorem code_5362 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5362]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8357],
          srcs := [PTX.Opnd.reg 8356, PTX.Opnd.reg 7896, PTX.Opnd.reg 7387] } } :=
  codeSlice_at shardCode_ok (i := 242) rfl

theorem code_5363 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5363]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4281, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 959] } } :=
  codeSlice_at shardCode_ok (i := 243) rfl

theorem code_5364 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5364]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4282, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 958] } } :=
  codeSlice_at shardCode_ok (i := 244) rfl

theorem code_5365 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5365]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8358],
          srcs := [PTX.Opnd.reg 4281, PTX.Opnd.reg 4282] } } :=
  codeSlice_at shardCode_ok (i := 245) rfl

theorem code_5366 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5366]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8359],
          srcs := [PTX.Opnd.reg 8358, PTX.Opnd.reg 7896, PTX.Opnd.reg 7388] } } :=
  codeSlice_at shardCode_ok (i := 246) rfl

theorem code_5367 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5367]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4283, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 957] } } :=
  codeSlice_at shardCode_ok (i := 247) rfl

theorem code_5368 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5368]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4284, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 956] } } :=
  codeSlice_at shardCode_ok (i := 248) rfl

theorem code_5369 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5369]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8360],
          srcs := [PTX.Opnd.reg 4283, PTX.Opnd.reg 4284] } } :=
  codeSlice_at shardCode_ok (i := 249) rfl

theorem code_5370 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5370]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8361],
          srcs := [PTX.Opnd.reg 8360, PTX.Opnd.reg 7896, PTX.Opnd.reg 7389] } } :=
  codeSlice_at shardCode_ok (i := 250) rfl

theorem code_5371 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5371]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4285, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 955] } } :=
  codeSlice_at shardCode_ok (i := 251) rfl

theorem code_5372 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5372]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4286, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 954] } } :=
  codeSlice_at shardCode_ok (i := 252) rfl

theorem code_5373 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5373]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8362],
          srcs := [PTX.Opnd.reg 4285, PTX.Opnd.reg 4286] } } :=
  codeSlice_at shardCode_ok (i := 253) rfl

theorem code_5374 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5374]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8363],
          srcs := [PTX.Opnd.reg 8362, PTX.Opnd.reg 7896, PTX.Opnd.reg 7390] } } :=
  codeSlice_at shardCode_ok (i := 254) rfl

theorem code_5375 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5375]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4287, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 969] } } :=
  codeSlice_at shardCode_ok (i := 255) rfl

theorem code_5376 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5376]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4288, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 968] } } :=
  codeSlice_at shardCode_ok (i := 256) rfl

theorem code_5377 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5377]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8364],
          srcs := [PTX.Opnd.reg 4287, PTX.Opnd.reg 4288] } } :=
  codeSlice_at shardCode_ok (i := 257) rfl

theorem code_5378 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5378]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8365],
          srcs := [PTX.Opnd.reg 8364, PTX.Opnd.reg 7896, PTX.Opnd.reg 7391] } } :=
  codeSlice_at shardCode_ok (i := 258) rfl

theorem code_5379 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5379]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4289, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 967] } } :=
  codeSlice_at shardCode_ok (i := 259) rfl

theorem code_5380 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5380]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4290, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 966] } } :=
  codeSlice_at shardCode_ok (i := 260) rfl

theorem code_5381 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5381]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8366],
          srcs := [PTX.Opnd.reg 4289, PTX.Opnd.reg 4290] } } :=
  codeSlice_at shardCode_ok (i := 261) rfl

theorem code_5382 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5382]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8367],
          srcs := [PTX.Opnd.reg 8366, PTX.Opnd.reg 7896, PTX.Opnd.reg 7392] } } :=
  codeSlice_at shardCode_ok (i := 262) rfl

theorem code_5383 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5383]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4291, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 965] } } :=
  codeSlice_at shardCode_ok (i := 263) rfl

theorem code_5384 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5384]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4292, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 964] } } :=
  codeSlice_at shardCode_ok (i := 264) rfl

theorem code_5385 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5385]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8368],
          srcs := [PTX.Opnd.reg 4291, PTX.Opnd.reg 4292] } } :=
  codeSlice_at shardCode_ok (i := 265) rfl

theorem code_5386 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5386]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8369],
          srcs := [PTX.Opnd.reg 8368, PTX.Opnd.reg 7896, PTX.Opnd.reg 7393] } } :=
  codeSlice_at shardCode_ok (i := 266) rfl

theorem code_5387 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5387]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4293, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 963] } } :=
  codeSlice_at shardCode_ok (i := 267) rfl

theorem code_5388 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5388]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4294, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 962] } } :=
  codeSlice_at shardCode_ok (i := 268) rfl

theorem code_5389 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5389]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8370],
          srcs := [PTX.Opnd.reg 4293, PTX.Opnd.reg 4294] } } :=
  codeSlice_at shardCode_ok (i := 269) rfl

theorem code_5390 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5390]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8371],
          srcs := [PTX.Opnd.reg 8370, PTX.Opnd.reg 7896, PTX.Opnd.reg 7394] } } :=
  codeSlice_at shardCode_ok (i := 270) rfl

theorem code_5391 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5391]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4295, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 977] } } :=
  codeSlice_at shardCode_ok (i := 271) rfl

theorem code_5392 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5392]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4296, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 976] } } :=
  codeSlice_at shardCode_ok (i := 272) rfl

theorem code_5393 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5393]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8372],
          srcs := [PTX.Opnd.reg 4295, PTX.Opnd.reg 4296] } } :=
  codeSlice_at shardCode_ok (i := 273) rfl

theorem code_5394 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5394]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8373],
          srcs := [PTX.Opnd.reg 8372, PTX.Opnd.reg 7896, PTX.Opnd.reg 7395] } } :=
  codeSlice_at shardCode_ok (i := 274) rfl

theorem code_5395 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5395]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4297, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 975] } } :=
  codeSlice_at shardCode_ok (i := 275) rfl

theorem code_5396 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5396]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4298, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 974] } } :=
  codeSlice_at shardCode_ok (i := 276) rfl

theorem code_5397 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5397]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8374],
          srcs := [PTX.Opnd.reg 4297, PTX.Opnd.reg 4298] } } :=
  codeSlice_at shardCode_ok (i := 277) rfl

theorem code_5398 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5398]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8375],
          srcs := [PTX.Opnd.reg 8374, PTX.Opnd.reg 7896, PTX.Opnd.reg 7396] } } :=
  codeSlice_at shardCode_ok (i := 278) rfl

theorem code_5399 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5399]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4299, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 973] } } :=
  codeSlice_at shardCode_ok (i := 279) rfl

theorem code_5400 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5400]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4300, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 972] } } :=
  codeSlice_at shardCode_ok (i := 280) rfl

theorem code_5401 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5401]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8376],
          srcs := [PTX.Opnd.reg 4299, PTX.Opnd.reg 4300] } } :=
  codeSlice_at shardCode_ok (i := 281) rfl

theorem code_5402 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5402]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8377],
          srcs := [PTX.Opnd.reg 8376, PTX.Opnd.reg 7896, PTX.Opnd.reg 7397] } } :=
  codeSlice_at shardCode_ok (i := 282) rfl

theorem code_5403 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5403]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4301, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 971] } } :=
  codeSlice_at shardCode_ok (i := 283) rfl

theorem code_5404 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5404]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4302, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 970] } } :=
  codeSlice_at shardCode_ok (i := 284) rfl

theorem code_5405 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5405]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8378],
          srcs := [PTX.Opnd.reg 4301, PTX.Opnd.reg 4302] } } :=
  codeSlice_at shardCode_ok (i := 285) rfl

theorem code_5406 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5406]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8379],
          srcs := [PTX.Opnd.reg 8378, PTX.Opnd.reg 7896, PTX.Opnd.reg 7398] } } :=
  codeSlice_at shardCode_ok (i := 286) rfl

theorem code_5407 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5407]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4303, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 985] } } :=
  codeSlice_at shardCode_ok (i := 287) rfl

theorem code_5408 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5408]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4304, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 984] } } :=
  codeSlice_at shardCode_ok (i := 288) rfl

theorem code_5409 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5409]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8380],
          srcs := [PTX.Opnd.reg 4303, PTX.Opnd.reg 4304] } } :=
  codeSlice_at shardCode_ok (i := 289) rfl

theorem code_5410 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5410]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8381],
          srcs := [PTX.Opnd.reg 8380, PTX.Opnd.reg 7896, PTX.Opnd.reg 7399] } } :=
  codeSlice_at shardCode_ok (i := 290) rfl

theorem code_5411 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5411]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4305, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 983] } } :=
  codeSlice_at shardCode_ok (i := 291) rfl

theorem code_5412 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5412]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4306, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 982] } } :=
  codeSlice_at shardCode_ok (i := 292) rfl

theorem code_5413 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5413]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8382],
          srcs := [PTX.Opnd.reg 4305, PTX.Opnd.reg 4306] } } :=
  codeSlice_at shardCode_ok (i := 293) rfl

theorem code_5414 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5414]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8383],
          srcs := [PTX.Opnd.reg 8382, PTX.Opnd.reg 7896, PTX.Opnd.reg 7400] } } :=
  codeSlice_at shardCode_ok (i := 294) rfl

theorem code_5415 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5415]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4307, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 981] } } :=
  codeSlice_at shardCode_ok (i := 295) rfl

theorem code_5416 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5416]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4308, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 980] } } :=
  codeSlice_at shardCode_ok (i := 296) rfl

theorem code_5417 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5417]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8384],
          srcs := [PTX.Opnd.reg 4307, PTX.Opnd.reg 4308] } } :=
  codeSlice_at shardCode_ok (i := 297) rfl

theorem code_5418 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5418]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8385],
          srcs := [PTX.Opnd.reg 8384, PTX.Opnd.reg 7896, PTX.Opnd.reg 7401] } } :=
  codeSlice_at shardCode_ok (i := 298) rfl

theorem code_5419 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5419]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4309, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 979] } } :=
  codeSlice_at shardCode_ok (i := 299) rfl

theorem code_5420 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5420]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4310, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 978] } } :=
  codeSlice_at shardCode_ok (i := 300) rfl

theorem code_5421 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5421]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8386],
          srcs := [PTX.Opnd.reg 4309, PTX.Opnd.reg 4310] } } :=
  codeSlice_at shardCode_ok (i := 301) rfl

theorem code_5422 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5422]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8387],
          srcs := [PTX.Opnd.reg 8386, PTX.Opnd.reg 7896, PTX.Opnd.reg 7402] } } :=
  codeSlice_at shardCode_ok (i := 302) rfl

theorem code_5423 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5423]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4311, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 993] } } :=
  codeSlice_at shardCode_ok (i := 303) rfl

theorem code_5424 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5424]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4312, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 992] } } :=
  codeSlice_at shardCode_ok (i := 304) rfl

theorem code_5425 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5425]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8388],
          srcs := [PTX.Opnd.reg 4311, PTX.Opnd.reg 4312] } } :=
  codeSlice_at shardCode_ok (i := 305) rfl

theorem code_5426 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5426]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8389],
          srcs := [PTX.Opnd.reg 8388, PTX.Opnd.reg 7896, PTX.Opnd.reg 7403] } } :=
  codeSlice_at shardCode_ok (i := 306) rfl

theorem code_5427 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5427]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4313, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 991] } } :=
  codeSlice_at shardCode_ok (i := 307) rfl

theorem code_5428 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5428]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4314, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 990] } } :=
  codeSlice_at shardCode_ok (i := 308) rfl

theorem code_5429 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5429]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8390],
          srcs := [PTX.Opnd.reg 4313, PTX.Opnd.reg 4314] } } :=
  codeSlice_at shardCode_ok (i := 309) rfl

theorem code_5430 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5430]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8391],
          srcs := [PTX.Opnd.reg 8390, PTX.Opnd.reg 7896, PTX.Opnd.reg 7404] } } :=
  codeSlice_at shardCode_ok (i := 310) rfl

theorem code_5431 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5431]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4315, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 989] } } :=
  codeSlice_at shardCode_ok (i := 311) rfl

theorem code_5432 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5432]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4316, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 988] } } :=
  codeSlice_at shardCode_ok (i := 312) rfl

theorem code_5433 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5433]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8392],
          srcs := [PTX.Opnd.reg 4315, PTX.Opnd.reg 4316] } } :=
  codeSlice_at shardCode_ok (i := 313) rfl

theorem code_5434 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5434]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8393],
          srcs := [PTX.Opnd.reg 8392, PTX.Opnd.reg 7896, PTX.Opnd.reg 7405] } } :=
  codeSlice_at shardCode_ok (i := 314) rfl

theorem code_5435 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5435]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4317, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 987] } } :=
  codeSlice_at shardCode_ok (i := 315) rfl

theorem code_5436 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5436]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4318, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 986] } } :=
  codeSlice_at shardCode_ok (i := 316) rfl

theorem code_5437 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5437]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8394],
          srcs := [PTX.Opnd.reg 4317, PTX.Opnd.reg 4318] } } :=
  codeSlice_at shardCode_ok (i := 317) rfl

theorem code_5438 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5438]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8395],
          srcs := [PTX.Opnd.reg 8394, PTX.Opnd.reg 7896, PTX.Opnd.reg 7406] } } :=
  codeSlice_at shardCode_ok (i := 318) rfl

theorem code_5439 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5439]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4319, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1001] } } :=
  codeSlice_at shardCode_ok (i := 319) rfl

theorem code_5440 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5440]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4320, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1000] } } :=
  codeSlice_at shardCode_ok (i := 320) rfl

theorem code_5441 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5441]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8396],
          srcs := [PTX.Opnd.reg 4319, PTX.Opnd.reg 4320] } } :=
  codeSlice_at shardCode_ok (i := 321) rfl

theorem code_5442 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5442]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8397],
          srcs := [PTX.Opnd.reg 8396, PTX.Opnd.reg 7896, PTX.Opnd.reg 7407] } } :=
  codeSlice_at shardCode_ok (i := 322) rfl

theorem code_5443 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5443]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4321, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 999] } } :=
  codeSlice_at shardCode_ok (i := 323) rfl

theorem code_5444 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5444]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4322, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 998] } } :=
  codeSlice_at shardCode_ok (i := 324) rfl

theorem code_5445 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5445]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8398],
          srcs := [PTX.Opnd.reg 4321, PTX.Opnd.reg 4322] } } :=
  codeSlice_at shardCode_ok (i := 325) rfl

theorem code_5446 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5446]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8399],
          srcs := [PTX.Opnd.reg 8398, PTX.Opnd.reg 7896, PTX.Opnd.reg 7408] } } :=
  codeSlice_at shardCode_ok (i := 326) rfl

theorem code_5447 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5447]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4323, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 997] } } :=
  codeSlice_at shardCode_ok (i := 327) rfl

theorem code_5448 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5448]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4324, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 996] } } :=
  codeSlice_at shardCode_ok (i := 328) rfl

theorem code_5449 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5449]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8400],
          srcs := [PTX.Opnd.reg 4323, PTX.Opnd.reg 4324] } } :=
  codeSlice_at shardCode_ok (i := 329) rfl

theorem code_5450 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5450]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8401],
          srcs := [PTX.Opnd.reg 8400, PTX.Opnd.reg 7896, PTX.Opnd.reg 7409] } } :=
  codeSlice_at shardCode_ok (i := 330) rfl

theorem code_5451 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5451]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4325, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 995] } } :=
  codeSlice_at shardCode_ok (i := 331) rfl

theorem code_5452 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5452]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4326, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 994] } } :=
  codeSlice_at shardCode_ok (i := 332) rfl

theorem code_5453 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5453]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8402],
          srcs := [PTX.Opnd.reg 4325, PTX.Opnd.reg 4326] } } :=
  codeSlice_at shardCode_ok (i := 333) rfl

theorem code_5454 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5454]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8403],
          srcs := [PTX.Opnd.reg 8402, PTX.Opnd.reg 7896, PTX.Opnd.reg 7410] } } :=
  codeSlice_at shardCode_ok (i := 334) rfl

theorem code_5455 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5455]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4327, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1009] } } :=
  codeSlice_at shardCode_ok (i := 335) rfl

theorem code_5456 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5456]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4328, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1008] } } :=
  codeSlice_at shardCode_ok (i := 336) rfl

theorem code_5457 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5457]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8404],
          srcs := [PTX.Opnd.reg 4327, PTX.Opnd.reg 4328] } } :=
  codeSlice_at shardCode_ok (i := 337) rfl

theorem code_5458 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5458]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8405],
          srcs := [PTX.Opnd.reg 8404, PTX.Opnd.reg 7896, PTX.Opnd.reg 7411] } } :=
  codeSlice_at shardCode_ok (i := 338) rfl

theorem code_5459 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5459]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4329, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1007] } } :=
  codeSlice_at shardCode_ok (i := 339) rfl

theorem code_5460 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5460]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4330, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1006] } } :=
  codeSlice_at shardCode_ok (i := 340) rfl

theorem code_5461 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5461]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8406],
          srcs := [PTX.Opnd.reg 4329, PTX.Opnd.reg 4330] } } :=
  codeSlice_at shardCode_ok (i := 341) rfl

theorem code_5462 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5462]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8407],
          srcs := [PTX.Opnd.reg 8406, PTX.Opnd.reg 7896, PTX.Opnd.reg 7412] } } :=
  codeSlice_at shardCode_ok (i := 342) rfl

theorem code_5463 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5463]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4331, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1005] } } :=
  codeSlice_at shardCode_ok (i := 343) rfl

theorem code_5464 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5464]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4332, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1004] } } :=
  codeSlice_at shardCode_ok (i := 344) rfl

theorem code_5465 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5465]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8408],
          srcs := [PTX.Opnd.reg 4331, PTX.Opnd.reg 4332] } } :=
  codeSlice_at shardCode_ok (i := 345) rfl

theorem code_5466 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5466]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8409],
          srcs := [PTX.Opnd.reg 8408, PTX.Opnd.reg 7896, PTX.Opnd.reg 7413] } } :=
  codeSlice_at shardCode_ok (i := 346) rfl

theorem code_5467 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5467]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4333, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1003] } } :=
  codeSlice_at shardCode_ok (i := 347) rfl

theorem code_5468 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5468]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4334, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1002] } } :=
  codeSlice_at shardCode_ok (i := 348) rfl

theorem code_5469 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5469]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8410],
          srcs := [PTX.Opnd.reg 4333, PTX.Opnd.reg 4334] } } :=
  codeSlice_at shardCode_ok (i := 349) rfl

theorem code_5470 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5470]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8411],
          srcs := [PTX.Opnd.reg 8410, PTX.Opnd.reg 7896, PTX.Opnd.reg 7414] } } :=
  codeSlice_at shardCode_ok (i := 350) rfl

theorem code_5471 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5471]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4335, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1017] } } :=
  codeSlice_at shardCode_ok (i := 351) rfl

theorem code_5472 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5472]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4336, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1016] } } :=
  codeSlice_at shardCode_ok (i := 352) rfl

theorem code_5473 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5473]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8412],
          srcs := [PTX.Opnd.reg 4335, PTX.Opnd.reg 4336] } } :=
  codeSlice_at shardCode_ok (i := 353) rfl

theorem code_5474 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5474]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8413],
          srcs := [PTX.Opnd.reg 8412, PTX.Opnd.reg 7896, PTX.Opnd.reg 7415] } } :=
  codeSlice_at shardCode_ok (i := 354) rfl

theorem code_5475 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5475]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4337, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1015] } } :=
  codeSlice_at shardCode_ok (i := 355) rfl

theorem code_5476 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5476]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4338, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1014] } } :=
  codeSlice_at shardCode_ok (i := 356) rfl

theorem code_5477 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5477]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8414],
          srcs := [PTX.Opnd.reg 4337, PTX.Opnd.reg 4338] } } :=
  codeSlice_at shardCode_ok (i := 357) rfl

theorem code_5478 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5478]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8415],
          srcs := [PTX.Opnd.reg 8414, PTX.Opnd.reg 7896, PTX.Opnd.reg 7416] } } :=
  codeSlice_at shardCode_ok (i := 358) rfl

theorem code_5479 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5479]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4339, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1013] } } :=
  codeSlice_at shardCode_ok (i := 359) rfl

theorem code_5480 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5480]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4340, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1012] } } :=
  codeSlice_at shardCode_ok (i := 360) rfl

theorem code_5481 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5481]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8416],
          srcs := [PTX.Opnd.reg 4339, PTX.Opnd.reg 4340] } } :=
  codeSlice_at shardCode_ok (i := 361) rfl

theorem code_5482 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5482]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8417],
          srcs := [PTX.Opnd.reg 8416, PTX.Opnd.reg 7896, PTX.Opnd.reg 7417] } } :=
  codeSlice_at shardCode_ok (i := 362) rfl

theorem code_5483 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5483]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4341, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1011] } } :=
  codeSlice_at shardCode_ok (i := 363) rfl

theorem code_5484 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5484]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4342, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1010] } } :=
  codeSlice_at shardCode_ok (i := 364) rfl

theorem code_5485 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5485]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8418],
          srcs := [PTX.Opnd.reg 4341, PTX.Opnd.reg 4342] } } :=
  codeSlice_at shardCode_ok (i := 365) rfl

theorem code_5486 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5486]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8419],
          srcs := [PTX.Opnd.reg 8418, PTX.Opnd.reg 7896, PTX.Opnd.reg 7418] } } :=
  codeSlice_at shardCode_ok (i := 366) rfl

theorem code_5487 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5487]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4343, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1025] } } :=
  codeSlice_at shardCode_ok (i := 367) rfl

theorem code_5488 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5488]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4344, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1024] } } :=
  codeSlice_at shardCode_ok (i := 368) rfl

theorem code_5489 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5489]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8420],
          srcs := [PTX.Opnd.reg 4343, PTX.Opnd.reg 4344] } } :=
  codeSlice_at shardCode_ok (i := 369) rfl

theorem code_5490 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5490]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8421],
          srcs := [PTX.Opnd.reg 8420, PTX.Opnd.reg 7896, PTX.Opnd.reg 7419] } } :=
  codeSlice_at shardCode_ok (i := 370) rfl

theorem code_5491 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5491]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4345, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1023] } } :=
  codeSlice_at shardCode_ok (i := 371) rfl

theorem code_5492 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5492]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4346, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1022] } } :=
  codeSlice_at shardCode_ok (i := 372) rfl

theorem code_5493 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5493]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8422],
          srcs := [PTX.Opnd.reg 4345, PTX.Opnd.reg 4346] } } :=
  codeSlice_at shardCode_ok (i := 373) rfl

theorem code_5494 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5494]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8423],
          srcs := [PTX.Opnd.reg 8422, PTX.Opnd.reg 7896, PTX.Opnd.reg 7420] } } :=
  codeSlice_at shardCode_ok (i := 374) rfl

theorem code_5495 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5495]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4347, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1021] } } :=
  codeSlice_at shardCode_ok (i := 375) rfl

theorem code_5496 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5496]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4348, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1020] } } :=
  codeSlice_at shardCode_ok (i := 376) rfl

theorem code_5497 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5497]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8424],
          srcs := [PTX.Opnd.reg 4347, PTX.Opnd.reg 4348] } } :=
  codeSlice_at shardCode_ok (i := 377) rfl

theorem code_5498 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5498]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8425],
          srcs := [PTX.Opnd.reg 8424, PTX.Opnd.reg 7896, PTX.Opnd.reg 7421] } } :=
  codeSlice_at shardCode_ok (i := 378) rfl

theorem code_5499 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5499]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4349, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1019] } } :=
  codeSlice_at shardCode_ok (i := 379) rfl

theorem code_5500 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5500]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4350, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1018] } } :=
  codeSlice_at shardCode_ok (i := 380) rfl

theorem code_5501 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5501]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8426],
          srcs := [PTX.Opnd.reg 4349, PTX.Opnd.reg 4350] } } :=
  codeSlice_at shardCode_ok (i := 381) rfl

theorem code_5502 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5502]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8427],
          srcs := [PTX.Opnd.reg 8426, PTX.Opnd.reg 7896, PTX.Opnd.reg 7422] } } :=
  codeSlice_at shardCode_ok (i := 382) rfl

theorem code_5503 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5503]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4351, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1033] } } :=
  codeSlice_at shardCode_ok (i := 383) rfl

theorem code_5504 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5504]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4352, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1032] } } :=
  codeSlice_at shardCode_ok (i := 384) rfl

theorem code_5505 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5505]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8428],
          srcs := [PTX.Opnd.reg 4351, PTX.Opnd.reg 4352] } } :=
  codeSlice_at shardCode_ok (i := 385) rfl

theorem code_5506 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5506]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8429],
          srcs := [PTX.Opnd.reg 8428, PTX.Opnd.reg 7896, PTX.Opnd.reg 7423] } } :=
  codeSlice_at shardCode_ok (i := 386) rfl

theorem code_5507 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5507]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4353, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1031] } } :=
  codeSlice_at shardCode_ok (i := 387) rfl

theorem code_5508 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5508]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4354, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1030] } } :=
  codeSlice_at shardCode_ok (i := 388) rfl

theorem code_5509 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5509]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8430],
          srcs := [PTX.Opnd.reg 4353, PTX.Opnd.reg 4354] } } :=
  codeSlice_at shardCode_ok (i := 389) rfl

theorem code_5510 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5510]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8431],
          srcs := [PTX.Opnd.reg 8430, PTX.Opnd.reg 7896, PTX.Opnd.reg 7424] } } :=
  codeSlice_at shardCode_ok (i := 390) rfl

theorem code_5511 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5511]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4355, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1029] } } :=
  codeSlice_at shardCode_ok (i := 391) rfl

theorem code_5512 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5512]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4356, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1028] } } :=
  codeSlice_at shardCode_ok (i := 392) rfl

theorem code_5513 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5513]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8432],
          srcs := [PTX.Opnd.reg 4355, PTX.Opnd.reg 4356] } } :=
  codeSlice_at shardCode_ok (i := 393) rfl

theorem code_5514 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5514]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8433],
          srcs := [PTX.Opnd.reg 8432, PTX.Opnd.reg 7896, PTX.Opnd.reg 7425] } } :=
  codeSlice_at shardCode_ok (i := 394) rfl

theorem code_5515 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5515]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4357, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1027] } } :=
  codeSlice_at shardCode_ok (i := 395) rfl

theorem code_5516 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5516]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4358, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1026] } } :=
  codeSlice_at shardCode_ok (i := 396) rfl

theorem code_5517 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5517]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8434],
          srcs := [PTX.Opnd.reg 4357, PTX.Opnd.reg 4358] } } :=
  codeSlice_at shardCode_ok (i := 397) rfl

theorem code_5518 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5518]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8435],
          srcs := [PTX.Opnd.reg 8434, PTX.Opnd.reg 7896, PTX.Opnd.reg 7426] } } :=
  codeSlice_at shardCode_ok (i := 398) rfl

theorem code_5519 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5519]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4359, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1041] } } :=
  codeSlice_at shardCode_ok (i := 399) rfl

theorem code_5520 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5520]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4360, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1040] } } :=
  codeSlice_at shardCode_ok (i := 400) (by kernel_rfl)

theorem code_5521 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5521]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8436],
          srcs := [PTX.Opnd.reg 4359, PTX.Opnd.reg 4360] } } :=
  codeSlice_at shardCode_ok (i := 401) (by kernel_rfl)

theorem code_5522 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5522]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8437],
          srcs := [PTX.Opnd.reg 8436, PTX.Opnd.reg 7896, PTX.Opnd.reg 7427] } } :=
  codeSlice_at shardCode_ok (i := 402) (by kernel_rfl)

theorem code_5523 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5523]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4361, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1039] } } :=
  codeSlice_at shardCode_ok (i := 403) (by kernel_rfl)

theorem code_5524 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5524]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4362, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1038] } } :=
  codeSlice_at shardCode_ok (i := 404) (by kernel_rfl)

theorem code_5525 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5525]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8438],
          srcs := [PTX.Opnd.reg 4361, PTX.Opnd.reg 4362] } } :=
  codeSlice_at shardCode_ok (i := 405) (by kernel_rfl)

theorem code_5526 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5526]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8439],
          srcs := [PTX.Opnd.reg 8438, PTX.Opnd.reg 7896, PTX.Opnd.reg 7428] } } :=
  codeSlice_at shardCode_ok (i := 406) (by kernel_rfl)

theorem code_5527 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5527]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4363, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1037] } } :=
  codeSlice_at shardCode_ok (i := 407) (by kernel_rfl)

theorem code_5528 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5528]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4364, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1036] } } :=
  codeSlice_at shardCode_ok (i := 408) (by kernel_rfl)

theorem code_5529 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5529]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8440],
          srcs := [PTX.Opnd.reg 4363, PTX.Opnd.reg 4364] } } :=
  codeSlice_at shardCode_ok (i := 409) (by kernel_rfl)

theorem code_5530 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5530]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8441],
          srcs := [PTX.Opnd.reg 8440, PTX.Opnd.reg 7896, PTX.Opnd.reg 7429] } } :=
  codeSlice_at shardCode_ok (i := 410) (by kernel_rfl)

theorem code_5531 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5531]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4365, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1035] } } :=
  codeSlice_at shardCode_ok (i := 411) (by kernel_rfl)

theorem code_5532 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5532]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 4366, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1034] } } :=
  codeSlice_at shardCode_ok (i := 412) (by kernel_rfl)

theorem code_5533 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5533]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8442],
          srcs := [PTX.Opnd.reg 4365, PTX.Opnd.reg 4366] } } :=
  codeSlice_at shardCode_ok (i := 413) (by kernel_rfl)

theorem code_5534 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5534]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8443],
          srcs := [PTX.Opnd.reg 8442, PTX.Opnd.reg 7896, PTX.Opnd.reg 7430] } } :=
  codeSlice_at shardCode_ok (i := 414) (by kernel_rfl)

theorem code_5535 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5535]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 634],
          srcs := [PTX.Opnd.reg 7249, PTX.Opnd.reg 1361] } } :=
  codeSlice_at shardCode_ok (i := 415) (by kernel_rfl)

theorem code_5536 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5536]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4367, some 4368], srcs := [PTX.Opnd.reg 8317] } } :=
  codeSlice_at shardCode_ok (i := 416) (by kernel_rfl)

theorem code_5537 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5537]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4369],
          srcs := [PTX.Opnd.reg 7251, PTX.Opnd.reg 4367, PTX.Opnd.reg 4368] } } :=
  codeSlice_at shardCode_ok (i := 417) (by kernel_rfl)

theorem code_5538 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5538]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4370, some 4371], srcs := [PTX.Opnd.reg 8319] } } :=
  codeSlice_at shardCode_ok (i := 418) (by kernel_rfl)

theorem code_5539 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5539]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4372], srcs := [PTX.Opnd.reg 4370, PTX.Opnd.reg 4371] } } :=
  codeSlice_at shardCode_ok (i := 419) (by kernel_rfl)

theorem code_5540 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5540]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4373, some 4374], srcs := [PTX.Opnd.reg 8321] } } :=
  codeSlice_at shardCode_ok (i := 420) (by kernel_rfl)

theorem code_5541 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5541]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4375], srcs := [PTX.Opnd.reg 4373, PTX.Opnd.reg 4374] } } :=
  codeSlice_at shardCode_ok (i := 421) (by kernel_rfl)

theorem code_5542 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5542]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4376, some 4377], srcs := [PTX.Opnd.reg 8323] } } :=
  codeSlice_at shardCode_ok (i := 422) (by kernel_rfl)

theorem code_5543 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5543]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4378], srcs := [PTX.Opnd.reg 4376, PTX.Opnd.reg 4377] } } :=
  codeSlice_at shardCode_ok (i := 423) (by kernel_rfl)

theorem code_5544 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5544]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4379, some 4380], srcs := [PTX.Opnd.reg 8325] } } :=
  codeSlice_at shardCode_ok (i := 424) (by kernel_rfl)

theorem code_5545 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5545]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4381],
          srcs := [PTX.Opnd.reg 4369, PTX.Opnd.reg 4379, PTX.Opnd.reg 4380] } } :=
  codeSlice_at shardCode_ok (i := 425) (by kernel_rfl)

theorem code_5546 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5546]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4382, some 4383], srcs := [PTX.Opnd.reg 8327] } } :=
  codeSlice_at shardCode_ok (i := 426) (by kernel_rfl)

theorem code_5547 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5547]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4384],
          srcs := [PTX.Opnd.reg 4372, PTX.Opnd.reg 4382, PTX.Opnd.reg 4383] } } :=
  codeSlice_at shardCode_ok (i := 427) (by kernel_rfl)

theorem code_5548 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5548]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4385, some 4386], srcs := [PTX.Opnd.reg 8329] } } :=
  codeSlice_at shardCode_ok (i := 428) (by kernel_rfl)

theorem code_5549 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5549]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4387],
          srcs := [PTX.Opnd.reg 4375, PTX.Opnd.reg 4385, PTX.Opnd.reg 4386] } } :=
  codeSlice_at shardCode_ok (i := 429) (by kernel_rfl)

theorem code_5550 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5550]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4388, some 4389], srcs := [PTX.Opnd.reg 8331] } } :=
  codeSlice_at shardCode_ok (i := 430) (by kernel_rfl)

theorem code_5551 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5551]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4390],
          srcs := [PTX.Opnd.reg 4378, PTX.Opnd.reg 4388, PTX.Opnd.reg 4389] } } :=
  codeSlice_at shardCode_ok (i := 431) (by kernel_rfl)

theorem code_5552 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5552]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4391, some 4392], srcs := [PTX.Opnd.reg 8333] } } :=
  codeSlice_at shardCode_ok (i := 432) (by kernel_rfl)

theorem code_5553 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5553]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4393],
          srcs := [PTX.Opnd.reg 4381, PTX.Opnd.reg 4391, PTX.Opnd.reg 4392] } } :=
  codeSlice_at shardCode_ok (i := 433) (by kernel_rfl)

theorem code_5554 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5554]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4394, some 4395], srcs := [PTX.Opnd.reg 8335] } } :=
  codeSlice_at shardCode_ok (i := 434) (by kernel_rfl)

theorem code_5555 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5555]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4396],
          srcs := [PTX.Opnd.reg 4384, PTX.Opnd.reg 4394, PTX.Opnd.reg 4395] } } :=
  codeSlice_at shardCode_ok (i := 435) (by kernel_rfl)

theorem code_5556 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5556]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4397, some 4398], srcs := [PTX.Opnd.reg 8337] } } :=
  codeSlice_at shardCode_ok (i := 436) (by kernel_rfl)

theorem code_5557 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5557]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4399],
          srcs := [PTX.Opnd.reg 4387, PTX.Opnd.reg 4397, PTX.Opnd.reg 4398] } } :=
  codeSlice_at shardCode_ok (i := 437) (by kernel_rfl)

theorem code_5558 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5558]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4400, some 4401], srcs := [PTX.Opnd.reg 8339] } } :=
  codeSlice_at shardCode_ok (i := 438) (by kernel_rfl)

theorem code_5559 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5559]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4402],
          srcs := [PTX.Opnd.reg 4390, PTX.Opnd.reg 4400, PTX.Opnd.reg 4401] } } :=
  codeSlice_at shardCode_ok (i := 439) (by kernel_rfl)

theorem code_5560 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5560]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4403, some 4404], srcs := [PTX.Opnd.reg 8341] } } :=
  codeSlice_at shardCode_ok (i := 440) (by kernel_rfl)

theorem code_5561 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5561]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4405],
          srcs := [PTX.Opnd.reg 4393, PTX.Opnd.reg 4403, PTX.Opnd.reg 4404] } } :=
  codeSlice_at shardCode_ok (i := 441) (by kernel_rfl)

theorem code_5562 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5562]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4406, some 4407], srcs := [PTX.Opnd.reg 8343] } } :=
  codeSlice_at shardCode_ok (i := 442) (by kernel_rfl)

theorem code_5563 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5563]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4408],
          srcs := [PTX.Opnd.reg 4396, PTX.Opnd.reg 4406, PTX.Opnd.reg 4407] } } :=
  codeSlice_at shardCode_ok (i := 443) (by kernel_rfl)

theorem code_5564 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5564]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4409, some 4410], srcs := [PTX.Opnd.reg 8345] } } :=
  codeSlice_at shardCode_ok (i := 444) (by kernel_rfl)

theorem code_5565 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5565]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4411],
          srcs := [PTX.Opnd.reg 4399, PTX.Opnd.reg 4409, PTX.Opnd.reg 4410] } } :=
  codeSlice_at shardCode_ok (i := 445) (by kernel_rfl)

theorem code_5566 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5566]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4412, some 4413], srcs := [PTX.Opnd.reg 8347] } } :=
  codeSlice_at shardCode_ok (i := 446) (by kernel_rfl)

theorem code_5567 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5567]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4414],
          srcs := [PTX.Opnd.reg 4402, PTX.Opnd.reg 4412, PTX.Opnd.reg 4413] } } :=
  codeSlice_at shardCode_ok (i := 447) (by kernel_rfl)

theorem code_5568 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5568]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4415, some 4416], srcs := [PTX.Opnd.reg 8349] } } :=
  codeSlice_at shardCode_ok (i := 448) (by kernel_rfl)

theorem code_5569 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5569]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4417],
          srcs := [PTX.Opnd.reg 4405, PTX.Opnd.reg 4415, PTX.Opnd.reg 4416] } } :=
  codeSlice_at shardCode_ok (i := 449) (by kernel_rfl)

theorem code_5570 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5570]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4418, some 4419], srcs := [PTX.Opnd.reg 8351] } } :=
  codeSlice_at shardCode_ok (i := 450) (by kernel_rfl)

theorem code_5571 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5571]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4420],
          srcs := [PTX.Opnd.reg 4408, PTX.Opnd.reg 4418, PTX.Opnd.reg 4419] } } :=
  codeSlice_at shardCode_ok (i := 451) (by kernel_rfl)

theorem code_5572 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5572]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4421, some 4422], srcs := [PTX.Opnd.reg 8353] } } :=
  codeSlice_at shardCode_ok (i := 452) (by kernel_rfl)

theorem code_5573 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5573]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4423],
          srcs := [PTX.Opnd.reg 4411, PTX.Opnd.reg 4421, PTX.Opnd.reg 4422] } } :=
  codeSlice_at shardCode_ok (i := 453) (by kernel_rfl)

theorem code_5574 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5574]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4424, some 4425], srcs := [PTX.Opnd.reg 8355] } } :=
  codeSlice_at shardCode_ok (i := 454) (by kernel_rfl)

theorem code_5575 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5575]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4426],
          srcs := [PTX.Opnd.reg 4414, PTX.Opnd.reg 4424, PTX.Opnd.reg 4425] } } :=
  codeSlice_at shardCode_ok (i := 455) (by kernel_rfl)

theorem code_5576 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5576]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4427, some 4428], srcs := [PTX.Opnd.reg 8357] } } :=
  codeSlice_at shardCode_ok (i := 456) (by kernel_rfl)

theorem code_5577 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5577]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4429],
          srcs := [PTX.Opnd.reg 4417, PTX.Opnd.reg 4427, PTX.Opnd.reg 4428] } } :=
  codeSlice_at shardCode_ok (i := 457) (by kernel_rfl)

theorem code_5578 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5578]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4430, some 4431], srcs := [PTX.Opnd.reg 8359] } } :=
  codeSlice_at shardCode_ok (i := 458) (by kernel_rfl)

theorem code_5579 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5579]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4432],
          srcs := [PTX.Opnd.reg 4420, PTX.Opnd.reg 4430, PTX.Opnd.reg 4431] } } :=
  codeSlice_at shardCode_ok (i := 459) (by kernel_rfl)

theorem code_5580 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5580]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4433, some 4434], srcs := [PTX.Opnd.reg 8361] } } :=
  codeSlice_at shardCode_ok (i := 460) (by kernel_rfl)

theorem code_5581 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5581]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4435],
          srcs := [PTX.Opnd.reg 4423, PTX.Opnd.reg 4433, PTX.Opnd.reg 4434] } } :=
  codeSlice_at shardCode_ok (i := 461) (by kernel_rfl)

theorem code_5582 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5582]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4436, some 4437], srcs := [PTX.Opnd.reg 8363] } } :=
  codeSlice_at shardCode_ok (i := 462) (by kernel_rfl)

theorem code_5583 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5583]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4438],
          srcs := [PTX.Opnd.reg 4426, PTX.Opnd.reg 4436, PTX.Opnd.reg 4437] } } :=
  codeSlice_at shardCode_ok (i := 463) (by kernel_rfl)

theorem code_5584 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5584]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4439, some 4440], srcs := [PTX.Opnd.reg 8365] } } :=
  codeSlice_at shardCode_ok (i := 464) (by kernel_rfl)

theorem code_5585 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5585]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4441],
          srcs := [PTX.Opnd.reg 4429, PTX.Opnd.reg 4439, PTX.Opnd.reg 4440] } } :=
  codeSlice_at shardCode_ok (i := 465) (by kernel_rfl)

theorem code_5586 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5586]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4442, some 4443], srcs := [PTX.Opnd.reg 8367] } } :=
  codeSlice_at shardCode_ok (i := 466) (by kernel_rfl)

theorem code_5587 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5587]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4444],
          srcs := [PTX.Opnd.reg 4432, PTX.Opnd.reg 4442, PTX.Opnd.reg 4443] } } :=
  codeSlice_at shardCode_ok (i := 467) (by kernel_rfl)

theorem code_5588 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5588]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4445, some 4446], srcs := [PTX.Opnd.reg 8369] } } :=
  codeSlice_at shardCode_ok (i := 468) (by kernel_rfl)

theorem code_5589 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5589]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4447],
          srcs := [PTX.Opnd.reg 4435, PTX.Opnd.reg 4445, PTX.Opnd.reg 4446] } } :=
  codeSlice_at shardCode_ok (i := 469) (by kernel_rfl)

theorem code_5590 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5590]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4448, some 4449], srcs := [PTX.Opnd.reg 8371] } } :=
  codeSlice_at shardCode_ok (i := 470) (by kernel_rfl)

theorem code_5591 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5591]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4450],
          srcs := [PTX.Opnd.reg 4438, PTX.Opnd.reg 4448, PTX.Opnd.reg 4449] } } :=
  codeSlice_at shardCode_ok (i := 471) (by kernel_rfl)

theorem code_5592 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5592]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4451, some 4452], srcs := [PTX.Opnd.reg 8373] } } :=
  codeSlice_at shardCode_ok (i := 472) (by kernel_rfl)

theorem code_5593 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5593]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4453],
          srcs := [PTX.Opnd.reg 4441, PTX.Opnd.reg 4451, PTX.Opnd.reg 4452] } } :=
  codeSlice_at shardCode_ok (i := 473) (by kernel_rfl)

theorem code_5594 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5594]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4454, some 4455], srcs := [PTX.Opnd.reg 8375] } } :=
  codeSlice_at shardCode_ok (i := 474) (by kernel_rfl)

theorem code_5595 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5595]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4456],
          srcs := [PTX.Opnd.reg 4444, PTX.Opnd.reg 4454, PTX.Opnd.reg 4455] } } :=
  codeSlice_at shardCode_ok (i := 475) (by kernel_rfl)

theorem code_5596 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5596]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4457, some 4458], srcs := [PTX.Opnd.reg 8377] } } :=
  codeSlice_at shardCode_ok (i := 476) (by kernel_rfl)

theorem code_5597 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5597]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4459],
          srcs := [PTX.Opnd.reg 4447, PTX.Opnd.reg 4457, PTX.Opnd.reg 4458] } } :=
  codeSlice_at shardCode_ok (i := 477) (by kernel_rfl)

theorem code_5598 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5598]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4460, some 4461], srcs := [PTX.Opnd.reg 8379] } } :=
  codeSlice_at shardCode_ok (i := 478) (by kernel_rfl)

theorem code_5599 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5599]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4462],
          srcs := [PTX.Opnd.reg 4450, PTX.Opnd.reg 4460, PTX.Opnd.reg 4461] } } :=
  codeSlice_at shardCode_ok (i := 479) (by kernel_rfl)

theorem code_5600 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5600]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4463, some 4464], srcs := [PTX.Opnd.reg 8381] } } :=
  codeSlice_at shardCode_ok (i := 480) (by kernel_rfl)

theorem code_5601 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5601]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4465],
          srcs := [PTX.Opnd.reg 4453, PTX.Opnd.reg 4463, PTX.Opnd.reg 4464] } } :=
  codeSlice_at shardCode_ok (i := 481) (by kernel_rfl)

theorem code_5602 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5602]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4466, some 4467], srcs := [PTX.Opnd.reg 8383] } } :=
  codeSlice_at shardCode_ok (i := 482) (by kernel_rfl)

theorem code_5603 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5603]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4468],
          srcs := [PTX.Opnd.reg 4456, PTX.Opnd.reg 4466, PTX.Opnd.reg 4467] } } :=
  codeSlice_at shardCode_ok (i := 483) (by kernel_rfl)

theorem code_5604 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5604]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4469, some 4470], srcs := [PTX.Opnd.reg 8385] } } :=
  codeSlice_at shardCode_ok (i := 484) (by kernel_rfl)

theorem code_5605 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5605]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4471],
          srcs := [PTX.Opnd.reg 4459, PTX.Opnd.reg 4469, PTX.Opnd.reg 4470] } } :=
  codeSlice_at shardCode_ok (i := 485) (by kernel_rfl)

theorem code_5606 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5606]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4472, some 4473], srcs := [PTX.Opnd.reg 8387] } } :=
  codeSlice_at shardCode_ok (i := 486) (by kernel_rfl)

theorem code_5607 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5607]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4474],
          srcs := [PTX.Opnd.reg 4462, PTX.Opnd.reg 4472, PTX.Opnd.reg 4473] } } :=
  codeSlice_at shardCode_ok (i := 487) (by kernel_rfl)

theorem code_5608 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5608]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4475, some 4476], srcs := [PTX.Opnd.reg 8389] } } :=
  codeSlice_at shardCode_ok (i := 488) (by kernel_rfl)

theorem code_5609 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5609]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4477],
          srcs := [PTX.Opnd.reg 4465, PTX.Opnd.reg 4475, PTX.Opnd.reg 4476] } } :=
  codeSlice_at shardCode_ok (i := 489) (by kernel_rfl)

theorem code_5610 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5610]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4478, some 4479], srcs := [PTX.Opnd.reg 8391] } } :=
  codeSlice_at shardCode_ok (i := 490) (by kernel_rfl)

theorem code_5611 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5611]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4480],
          srcs := [PTX.Opnd.reg 4468, PTX.Opnd.reg 4478, PTX.Opnd.reg 4479] } } :=
  codeSlice_at shardCode_ok (i := 491) (by kernel_rfl)

theorem code_5612 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5612]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4481, some 4482], srcs := [PTX.Opnd.reg 8393] } } :=
  codeSlice_at shardCode_ok (i := 492) (by kernel_rfl)

theorem code_5613 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5613]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4483],
          srcs := [PTX.Opnd.reg 4471, PTX.Opnd.reg 4481, PTX.Opnd.reg 4482] } } :=
  codeSlice_at shardCode_ok (i := 493) (by kernel_rfl)

theorem code_5614 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5614]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4484, some 4485], srcs := [PTX.Opnd.reg 8395] } } :=
  codeSlice_at shardCode_ok (i := 494) (by kernel_rfl)

theorem code_5615 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5615]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4486],
          srcs := [PTX.Opnd.reg 4474, PTX.Opnd.reg 4484, PTX.Opnd.reg 4485] } } :=
  codeSlice_at shardCode_ok (i := 495) (by kernel_rfl)

theorem code_5616 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5616]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4487, some 4488], srcs := [PTX.Opnd.reg 8397] } } :=
  codeSlice_at shardCode_ok (i := 496) (by kernel_rfl)

theorem code_5617 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5617]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4489],
          srcs := [PTX.Opnd.reg 4477, PTX.Opnd.reg 4487, PTX.Opnd.reg 4488] } } :=
  codeSlice_at shardCode_ok (i := 497) (by kernel_rfl)

theorem code_5618 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5618]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4490, some 4491], srcs := [PTX.Opnd.reg 8399] } } :=
  codeSlice_at shardCode_ok (i := 498) (by kernel_rfl)

theorem code_5619 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5619]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4492],
          srcs := [PTX.Opnd.reg 4480, PTX.Opnd.reg 4490, PTX.Opnd.reg 4491] } } :=
  codeSlice_at shardCode_ok (i := 499) (by kernel_rfl)

theorem code_5620 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5620]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4493, some 4494], srcs := [PTX.Opnd.reg 8401] } } :=
  codeSlice_at shardCode_ok (i := 500) (by kernel_rfl)

theorem code_5621 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5621]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4495],
          srcs := [PTX.Opnd.reg 4483, PTX.Opnd.reg 4493, PTX.Opnd.reg 4494] } } :=
  codeSlice_at shardCode_ok (i := 501) (by kernel_rfl)

theorem code_5622 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5622]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4496, some 4497], srcs := [PTX.Opnd.reg 8403] } } :=
  codeSlice_at shardCode_ok (i := 502) (by kernel_rfl)

theorem code_5623 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5623]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4498],
          srcs := [PTX.Opnd.reg 4486, PTX.Opnd.reg 4496, PTX.Opnd.reg 4497] } } :=
  codeSlice_at shardCode_ok (i := 503) (by kernel_rfl)

theorem code_5624 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5624]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4499, some 4500], srcs := [PTX.Opnd.reg 8405] } } :=
  codeSlice_at shardCode_ok (i := 504) (by kernel_rfl)

theorem code_5625 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5625]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4501],
          srcs := [PTX.Opnd.reg 4489, PTX.Opnd.reg 4499, PTX.Opnd.reg 4500] } } :=
  codeSlice_at shardCode_ok (i := 505) (by kernel_rfl)

theorem code_5626 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5626]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4502, some 4503], srcs := [PTX.Opnd.reg 8407] } } :=
  codeSlice_at shardCode_ok (i := 506) (by kernel_rfl)

theorem code_5627 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5627]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4504],
          srcs := [PTX.Opnd.reg 4492, PTX.Opnd.reg 4502, PTX.Opnd.reg 4503] } } :=
  codeSlice_at shardCode_ok (i := 507) (by kernel_rfl)

theorem code_5628 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5628]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4505, some 4506], srcs := [PTX.Opnd.reg 8409] } } :=
  codeSlice_at shardCode_ok (i := 508) (by kernel_rfl)

theorem code_5629 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5629]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4507],
          srcs := [PTX.Opnd.reg 4495, PTX.Opnd.reg 4505, PTX.Opnd.reg 4506] } } :=
  codeSlice_at shardCode_ok (i := 509) (by kernel_rfl)

theorem code_5630 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5630]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 4508, some 4509], srcs := [PTX.Opnd.reg 8411] } } :=
  codeSlice_at shardCode_ok (i := 510) (by kernel_rfl)

theorem code_5631 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[5631]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 4510],
          srcs := [PTX.Opnd.reg 4498, PTX.Opnd.reg 4508, PTX.Opnd.reg 4509] } } :=
  codeSlice_at shardCode_ok (i := 511) (by kernel_rfl)

end PTX.Kernels.TmlFa4Fwd.Flow

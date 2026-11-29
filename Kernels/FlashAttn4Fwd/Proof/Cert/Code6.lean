-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashAttn4Fwd.Proof.Cert.Shard6

@[expose] public section

set_option linter.style.longLine false

namespace PTX.Kernels.FlashAttn4Fwd.Flow
open PTX PTX.V5.Cert PTX.Kernels.FlashAttn4Fwd.Proof.Shard6

theorem code_3072 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3072]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4554],
          srcs := [PTX.Opnd.reg 4064, PTX.Opnd.reg 4490, PTX.Opnd.reg 4489] } }) :=
  codeSlice_at shardCode_ok (i := 0) rfl

theorem code_3073 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3073]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2525, some 2526], srcs := [PTX.Opnd.reg 4554] } }) :=
  codeSlice_at shardCode_ok (i := 1) rfl

theorem code_3074 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3074]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 514], srcs := [PTX.Opnd.reg 2399] } }) :=
  codeSlice_at shardCode_ok (i := 2) rfl

theorem code_3075 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3075]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 515], srcs := [PTX.Opnd.reg 2400] } }) :=
  codeSlice_at shardCode_ok (i := 3) rfl

theorem code_3076 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3076]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 516], srcs := [PTX.Opnd.reg 2401] } }) :=
  codeSlice_at shardCode_ok (i := 4) rfl

theorem code_3077 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3077]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 517], srcs := [PTX.Opnd.reg 2402] } }) :=
  codeSlice_at shardCode_ok (i := 5) rfl

theorem code_3078 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3078]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 518], srcs := [PTX.Opnd.reg 2403] } }) :=
  codeSlice_at shardCode_ok (i := 6) rfl

theorem code_3079 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3079]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 519], srcs := [PTX.Opnd.reg 2404] } }) :=
  codeSlice_at shardCode_ok (i := 7) rfl

theorem code_3080 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3080]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 520], srcs := [PTX.Opnd.reg 2405] } }) :=
  codeSlice_at shardCode_ok (i := 8) rfl

theorem code_3081 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3081]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 521], srcs := [PTX.Opnd.reg 2406] } }) :=
  codeSlice_at shardCode_ok (i := 9) rfl

theorem code_3082 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3082]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 522], srcs := [PTX.Opnd.reg 2407] } }) :=
  codeSlice_at shardCode_ok (i := 10) rfl

theorem code_3083 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3083]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 523], srcs := [PTX.Opnd.reg 2408] } }) :=
  codeSlice_at shardCode_ok (i := 11) rfl

theorem code_3084 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3084]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 524], srcs := [PTX.Opnd.reg 2409] } }) :=
  codeSlice_at shardCode_ok (i := 12) rfl

theorem code_3085 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3085]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 525], srcs := [PTX.Opnd.reg 2410] } }) :=
  codeSlice_at shardCode_ok (i := 13) rfl

theorem code_3086 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3086]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 526], srcs := [PTX.Opnd.reg 2411] } }) :=
  codeSlice_at shardCode_ok (i := 14) rfl

theorem code_3087 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3087]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 527], srcs := [PTX.Opnd.reg 2412] } }) :=
  codeSlice_at shardCode_ok (i := 15) rfl

theorem code_3088 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3088]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 528], srcs := [PTX.Opnd.reg 2413] } }) :=
  codeSlice_at shardCode_ok (i := 16) rfl

theorem code_3089 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3089]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 529], srcs := [PTX.Opnd.reg 2414] } }) :=
  codeSlice_at shardCode_ok (i := 17) rfl

theorem code_3090 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3090]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 530], srcs := [PTX.Opnd.reg 2415] } }) :=
  codeSlice_at shardCode_ok (i := 18) rfl

theorem code_3091 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3091]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 531], srcs := [PTX.Opnd.reg 2416] } }) :=
  codeSlice_at shardCode_ok (i := 19) rfl

theorem code_3092 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3092]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 532], srcs := [PTX.Opnd.reg 2417] } }) :=
  codeSlice_at shardCode_ok (i := 20) rfl

theorem code_3093 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3093]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 533], srcs := [PTX.Opnd.reg 2418] } }) :=
  codeSlice_at shardCode_ok (i := 21) rfl

theorem code_3094 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3094]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 534], srcs := [PTX.Opnd.reg 2419] } }) :=
  codeSlice_at shardCode_ok (i := 22) rfl

theorem code_3095 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3095]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 535], srcs := [PTX.Opnd.reg 2420] } }) :=
  codeSlice_at shardCode_ok (i := 23) rfl

theorem code_3096 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3096]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 536], srcs := [PTX.Opnd.reg 2421] } }) :=
  codeSlice_at shardCode_ok (i := 24) rfl

theorem code_3097 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3097]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 537], srcs := [PTX.Opnd.reg 2422] } }) :=
  codeSlice_at shardCode_ok (i := 25) rfl

theorem code_3098 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3098]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 538], srcs := [PTX.Opnd.reg 2423] } }) :=
  codeSlice_at shardCode_ok (i := 26) rfl

theorem code_3099 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3099]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 539], srcs := [PTX.Opnd.reg 2424] } }) :=
  codeSlice_at shardCode_ok (i := 27) rfl

theorem code_3100 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3100]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 540], srcs := [PTX.Opnd.reg 2425] } }) :=
  codeSlice_at shardCode_ok (i := 28) rfl

theorem code_3101 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3101]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 541], srcs := [PTX.Opnd.reg 2426] } }) :=
  codeSlice_at shardCode_ok (i := 29) rfl

theorem code_3102 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3102]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 542], srcs := [PTX.Opnd.reg 2427] } }) :=
  codeSlice_at shardCode_ok (i := 30) rfl

theorem code_3103 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3103]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 543], srcs := [PTX.Opnd.reg 2428] } }) :=
  codeSlice_at shardCode_ok (i := 31) rfl

theorem code_3104 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3104]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 544], srcs := [PTX.Opnd.reg 2429] } }) :=
  codeSlice_at shardCode_ok (i := 32) rfl

theorem code_3105 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3105]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 545], srcs := [PTX.Opnd.reg 2430] } }) :=
  codeSlice_at shardCode_ok (i := 33) rfl

theorem code_3106 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3106]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2527, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 517, PTX.Opnd.reg 516] } }) :=
  codeSlice_at shardCode_ok (i := 34) rfl

theorem code_3107 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3107]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2528, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 515, PTX.Opnd.reg 514] } }) :=
  codeSlice_at shardCode_ok (i := 35) rfl

theorem code_3108 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3108]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4555],
          srcs := [PTX.Opnd.reg 2528, PTX.Opnd.reg 2527] } }) :=
  codeSlice_at shardCode_ok (i := 36) rfl

theorem code_3109 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3109]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2529, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 521, PTX.Opnd.reg 520] } }) :=
  codeSlice_at shardCode_ok (i := 37) rfl

theorem code_3110 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3110]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2530, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 519, PTX.Opnd.reg 518] } }) :=
  codeSlice_at shardCode_ok (i := 38) rfl

theorem code_3111 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3111]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4556],
          srcs := [PTX.Opnd.reg 2530, PTX.Opnd.reg 2529] } }) :=
  codeSlice_at shardCode_ok (i := 39) rfl

theorem code_3112 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3112]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2531, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 525, PTX.Opnd.reg 524] } }) :=
  codeSlice_at shardCode_ok (i := 40) rfl

theorem code_3113 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3113]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2532, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 523, PTX.Opnd.reg 522] } }) :=
  codeSlice_at shardCode_ok (i := 41) rfl

theorem code_3114 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3114]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4557],
          srcs := [PTX.Opnd.reg 2532, PTX.Opnd.reg 2531] } }) :=
  codeSlice_at shardCode_ok (i := 42) rfl

theorem code_3115 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3115]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2533, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 529, PTX.Opnd.reg 528] } }) :=
  codeSlice_at shardCode_ok (i := 43) rfl

theorem code_3116 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3116]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2534, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 527, PTX.Opnd.reg 526] } }) :=
  codeSlice_at shardCode_ok (i := 44) rfl

theorem code_3117 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3117]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4558],
          srcs := [PTX.Opnd.reg 2534, PTX.Opnd.reg 2533] } }) :=
  codeSlice_at shardCode_ok (i := 45) rfl

theorem code_3118 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3118]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2535, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 533, PTX.Opnd.reg 532] } }) :=
  codeSlice_at shardCode_ok (i := 46) rfl

theorem code_3119 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3119]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2536, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 531, PTX.Opnd.reg 530] } }) :=
  codeSlice_at shardCode_ok (i := 47) rfl

theorem code_3120 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3120]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4559],
          srcs := [PTX.Opnd.reg 2536, PTX.Opnd.reg 2535] } }) :=
  codeSlice_at shardCode_ok (i := 48) rfl

theorem code_3121 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3121]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2537, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 537, PTX.Opnd.reg 536] } }) :=
  codeSlice_at shardCode_ok (i := 49) rfl

theorem code_3122 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3122]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2538, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 535, PTX.Opnd.reg 534] } }) :=
  codeSlice_at shardCode_ok (i := 50) rfl

theorem code_3123 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3123]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4560],
          srcs := [PTX.Opnd.reg 2538, PTX.Opnd.reg 2537] } }) :=
  codeSlice_at shardCode_ok (i := 51) rfl

theorem code_3124 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3124]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2539, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 541, PTX.Opnd.reg 540] } }) :=
  codeSlice_at shardCode_ok (i := 52) rfl

theorem code_3125 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3125]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2540, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 539, PTX.Opnd.reg 538] } }) :=
  codeSlice_at shardCode_ok (i := 53) rfl

theorem code_3126 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3126]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4561],
          srcs := [PTX.Opnd.reg 2540, PTX.Opnd.reg 2539] } }) :=
  codeSlice_at shardCode_ok (i := 54) rfl

theorem code_3127 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3127]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2541, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 545, PTX.Opnd.reg 544] } }) :=
  codeSlice_at shardCode_ok (i := 55) rfl

theorem code_3128 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3128]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2542, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 543, PTX.Opnd.reg 542] } }) :=
  codeSlice_at shardCode_ok (i := 56) rfl

theorem code_3129 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3129]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4562],
          srcs := [PTX.Opnd.reg 2542, PTX.Opnd.reg 2541] } }) :=
  codeSlice_at shardCode_ok (i := 57) rfl

theorem code_3130 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3130]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 546], srcs := [PTX.Opnd.reg 2431] } }) :=
  codeSlice_at shardCode_ok (i := 58) rfl

theorem code_3131 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3131]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 547], srcs := [PTX.Opnd.reg 2432] } }) :=
  codeSlice_at shardCode_ok (i := 59) rfl

theorem code_3132 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3132]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 548], srcs := [PTX.Opnd.reg 2433] } }) :=
  codeSlice_at shardCode_ok (i := 60) rfl

theorem code_3133 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3133]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 549], srcs := [PTX.Opnd.reg 2434] } }) :=
  codeSlice_at shardCode_ok (i := 61) rfl

theorem code_3134 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3134]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 550], srcs := [PTX.Opnd.reg 2435] } }) :=
  codeSlice_at shardCode_ok (i := 62) rfl

theorem code_3135 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3135]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 551], srcs := [PTX.Opnd.reg 2436] } }) :=
  codeSlice_at shardCode_ok (i := 63) rfl

theorem code_3136 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3136]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2543], srcs := [PTX.Opnd.reg 2437, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 64) rfl

theorem code_3137 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3137]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2544], srcs := [PTX.Opnd.reg 2438, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 65) rfl

theorem code_3138 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3138]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4563],
          srcs := [PTX.Opnd.reg 2543, PTX.Opnd.reg 2544] } }) :=
  codeSlice_at shardCode_ok (i := 66) rfl

theorem code_3139 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3139]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2545],
          srcs := [PTX.Opnd.f32imm 1262485504] } }) :=
  codeSlice_at shardCode_ok (i := 67) rfl

theorem code_3140 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3140]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4564],
          srcs := [PTX.Opnd.reg 2545, PTX.Opnd.reg 2545] } }) :=
  codeSlice_at shardCode_ok (i := 68) rfl

theorem code_3141 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3141]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4565],
          srcs := [PTX.Opnd.reg 4563, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 69) rfl

theorem code_3142 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3142]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1982, some 1985], srcs := [PTX.Opnd.reg 4565] } }) :=
  codeSlice_at shardCode_ok (i := 70) rfl

theorem code_3143 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3143]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4566],
          srcs := [PTX.Opnd.reg 4565, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 71) rfl

theorem code_3144 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3144]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4567],
          srcs := [PTX.Opnd.reg 4563, PTX.Opnd.reg 4566] } }) :=
  codeSlice_at shardCode_ok (i := 72) rfl

theorem code_3145 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3145]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2546],
          srcs := [PTX.Opnd.f32imm 1047070372] } }) :=
  codeSlice_at shardCode_ok (i := 73) rfl

theorem code_3146 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3146]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4568],
          srcs := [PTX.Opnd.reg 2546, PTX.Opnd.reg 2546] } }) :=
  codeSlice_at shardCode_ok (i := 74) rfl

theorem code_3147 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3147]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2547],
          srcs := [PTX.Opnd.f32imm 1033760925] } }) :=
  codeSlice_at shardCode_ok (i := 75) rfl

theorem code_3148 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3148]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4569],
          srcs := [PTX.Opnd.reg 2547, PTX.Opnd.reg 2547] } }) :=
  codeSlice_at shardCode_ok (i := 76) rfl

theorem code_3149 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3149]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4570],
          srcs := [PTX.Opnd.reg 4569, PTX.Opnd.reg 4567, PTX.Opnd.reg 4568] } }) :=
  codeSlice_at shardCode_ok (i := 77) rfl

theorem code_3150 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3150]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2548],
          srcs := [PTX.Opnd.f32imm 1060238617] } }) :=
  codeSlice_at shardCode_ok (i := 78) rfl

theorem code_3151 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3151]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4571],
          srcs := [PTX.Opnd.reg 2548, PTX.Opnd.reg 2548] } }) :=
  codeSlice_at shardCode_ok (i := 79) rfl

theorem code_3152 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3152]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4572],
          srcs := [PTX.Opnd.reg 4570, PTX.Opnd.reg 4567, PTX.Opnd.reg 4571] } }) :=
  codeSlice_at shardCode_ok (i := 80) rfl

theorem code_3153 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3153]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2549],
          srcs := [PTX.Opnd.f32imm 1065353216] } }) :=
  codeSlice_at shardCode_ok (i := 81) rfl

theorem code_3154 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3154]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4573],
          srcs := [PTX.Opnd.reg 2549, PTX.Opnd.reg 2549] } }) :=
  codeSlice_at shardCode_ok (i := 82) rfl

theorem code_3155 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3155]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4574],
          srcs := [PTX.Opnd.reg 4572, PTX.Opnd.reg 4567, PTX.Opnd.reg 4573] } }) :=
  codeSlice_at shardCode_ok (i := 83) rfl

theorem code_3156 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3156]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1983, some 1986], srcs := [PTX.Opnd.reg 4574] } }) :=
  codeSlice_at shardCode_ok (i := 84) rfl

theorem code_3157 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3157]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5570],
          srcs := [PTX.Opnd.reg 1982] } }) :=
  codeSlice_at shardCode_ok (i := 85) rfl

theorem code_3158 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3158]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5571],
          srcs := [PTX.Opnd.reg 1983] } }) :=
  codeSlice_at shardCode_ok (i := 86) rfl

theorem code_3159 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3159]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5572], srcs := [PTX.Opnd.reg 5570, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 87) rfl

theorem code_3160 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3160]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5573], srcs := [PTX.Opnd.reg 5572, PTX.Opnd.reg 5571] } }) :=
  codeSlice_at shardCode_ok (i := 88) rfl

theorem code_3161 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3161]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1981],
          srcs := [PTX.Opnd.reg 5573] } }) :=
  codeSlice_at shardCode_ok (i := 89) rfl

theorem code_3162 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3162]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5574],
          srcs := [PTX.Opnd.reg 1985] } }) :=
  codeSlice_at shardCode_ok (i := 90) rfl

theorem code_3163 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3163]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5575],
          srcs := [PTX.Opnd.reg 1986] } }) :=
  codeSlice_at shardCode_ok (i := 91) rfl

theorem code_3164 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3164]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5576], srcs := [PTX.Opnd.reg 5574, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 92) rfl

theorem code_3165 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3165]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5577], srcs := [PTX.Opnd.reg 5576, PTX.Opnd.reg 5575] } }) :=
  codeSlice_at shardCode_ok (i := 93) rfl

theorem code_3166 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3166]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1984],
          srcs := [PTX.Opnd.reg 5577] } }) :=
  codeSlice_at shardCode_ok (i := 94) rfl

theorem code_3167 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3167]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2550], srcs := [PTX.Opnd.reg 2439, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 95) rfl

theorem code_3168 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3168]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2551], srcs := [PTX.Opnd.reg 2440, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 96) rfl

theorem code_3169 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3169]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4575],
          srcs := [PTX.Opnd.reg 2550, PTX.Opnd.reg 2551] } }) :=
  codeSlice_at shardCode_ok (i := 97) rfl

theorem code_3170 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3170]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4576],
          srcs := [PTX.Opnd.reg 4575, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 98) rfl

theorem code_3171 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3171]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1988, some 1991], srcs := [PTX.Opnd.reg 4576] } }) :=
  codeSlice_at shardCode_ok (i := 99) rfl

theorem code_3172 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3172]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4577],
          srcs := [PTX.Opnd.reg 4576, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 100) rfl

theorem code_3173 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3173]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4578],
          srcs := [PTX.Opnd.reg 4575, PTX.Opnd.reg 4577] } }) :=
  codeSlice_at shardCode_ok (i := 101) rfl

theorem code_3174 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3174]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4579],
          srcs := [PTX.Opnd.reg 4569, PTX.Opnd.reg 4578, PTX.Opnd.reg 4568] } }) :=
  codeSlice_at shardCode_ok (i := 102) rfl

theorem code_3175 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3175]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4580],
          srcs := [PTX.Opnd.reg 4579, PTX.Opnd.reg 4578, PTX.Opnd.reg 4571] } }) :=
  codeSlice_at shardCode_ok (i := 103) rfl

theorem code_3176 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3176]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4581],
          srcs := [PTX.Opnd.reg 4580, PTX.Opnd.reg 4578, PTX.Opnd.reg 4573] } }) :=
  codeSlice_at shardCode_ok (i := 104) rfl

theorem code_3177 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3177]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1989, some 1992], srcs := [PTX.Opnd.reg 4581] } }) :=
  codeSlice_at shardCode_ok (i := 105) rfl

theorem code_3178 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3178]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5578],
          srcs := [PTX.Opnd.reg 1988] } }) :=
  codeSlice_at shardCode_ok (i := 106) rfl

theorem code_3179 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3179]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5579],
          srcs := [PTX.Opnd.reg 1989] } }) :=
  codeSlice_at shardCode_ok (i := 107) rfl

theorem code_3180 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3180]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5580], srcs := [PTX.Opnd.reg 5578, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 108) rfl

theorem code_3181 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3181]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5581], srcs := [PTX.Opnd.reg 5580, PTX.Opnd.reg 5579] } }) :=
  codeSlice_at shardCode_ok (i := 109) rfl

theorem code_3182 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3182]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1987],
          srcs := [PTX.Opnd.reg 5581] } }) :=
  codeSlice_at shardCode_ok (i := 110) rfl

theorem code_3183 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3183]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5582],
          srcs := [PTX.Opnd.reg 1991] } }) :=
  codeSlice_at shardCode_ok (i := 111) rfl

theorem code_3184 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3184]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5583],
          srcs := [PTX.Opnd.reg 1992] } }) :=
  codeSlice_at shardCode_ok (i := 112) rfl

theorem code_3185 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3185]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5584], srcs := [PTX.Opnd.reg 5582, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 113) rfl

theorem code_3186 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3186]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5585], srcs := [PTX.Opnd.reg 5584, PTX.Opnd.reg 5583] } }) :=
  codeSlice_at shardCode_ok (i := 114) rfl

theorem code_3187 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3187]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1990],
          srcs := [PTX.Opnd.reg 5585] } }) :=
  codeSlice_at shardCode_ok (i := 115) rfl

theorem code_3188 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3188]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 552], srcs := [PTX.Opnd.reg 2441] } }) :=
  codeSlice_at shardCode_ok (i := 116) rfl

theorem code_3189 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3189]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 553], srcs := [PTX.Opnd.reg 2442] } }) :=
  codeSlice_at shardCode_ok (i := 117) rfl

theorem code_3190 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3190]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 554], srcs := [PTX.Opnd.reg 2443] } }) :=
  codeSlice_at shardCode_ok (i := 118) rfl

theorem code_3191 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3191]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 555], srcs := [PTX.Opnd.reg 2444] } }) :=
  codeSlice_at shardCode_ok (i := 119) rfl

theorem code_3192 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3192]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 556], srcs := [PTX.Opnd.reg 2445] } }) :=
  codeSlice_at shardCode_ok (i := 120) rfl

theorem code_3193 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3193]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 557], srcs := [PTX.Opnd.reg 2446] } }) :=
  codeSlice_at shardCode_ok (i := 121) rfl

theorem code_3194 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3194]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2552], srcs := [PTX.Opnd.reg 2447, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 122) rfl

theorem code_3195 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3195]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2553], srcs := [PTX.Opnd.reg 2448, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 123) rfl

theorem code_3196 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3196]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4582],
          srcs := [PTX.Opnd.reg 2552, PTX.Opnd.reg 2553] } }) :=
  codeSlice_at shardCode_ok (i := 124) rfl

theorem code_3197 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3197]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4583],
          srcs := [PTX.Opnd.reg 4582, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 125) rfl

theorem code_3198 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3198]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1994, some 1997], srcs := [PTX.Opnd.reg 4583] } }) :=
  codeSlice_at shardCode_ok (i := 126) rfl

theorem code_3199 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3199]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4584],
          srcs := [PTX.Opnd.reg 4583, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 127) rfl

theorem code_3200 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3200]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4585],
          srcs := [PTX.Opnd.reg 4582, PTX.Opnd.reg 4584] } }) :=
  codeSlice_at shardCode_ok (i := 128) rfl

theorem code_3201 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3201]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4586],
          srcs := [PTX.Opnd.reg 4569, PTX.Opnd.reg 4585, PTX.Opnd.reg 4568] } }) :=
  codeSlice_at shardCode_ok (i := 129) rfl

theorem code_3202 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3202]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4587],
          srcs := [PTX.Opnd.reg 4586, PTX.Opnd.reg 4585, PTX.Opnd.reg 4571] } }) :=
  codeSlice_at shardCode_ok (i := 130) rfl

theorem code_3203 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3203]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4588],
          srcs := [PTX.Opnd.reg 4587, PTX.Opnd.reg 4585, PTX.Opnd.reg 4573] } }) :=
  codeSlice_at shardCode_ok (i := 131) rfl

theorem code_3204 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3204]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 1995, some 1998], srcs := [PTX.Opnd.reg 4588] } }) :=
  codeSlice_at shardCode_ok (i := 132) rfl

theorem code_3205 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3205]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5586],
          srcs := [PTX.Opnd.reg 1994] } }) :=
  codeSlice_at shardCode_ok (i := 133) rfl

theorem code_3206 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3206]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5587],
          srcs := [PTX.Opnd.reg 1995] } }) :=
  codeSlice_at shardCode_ok (i := 134) rfl

theorem code_3207 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3207]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5588], srcs := [PTX.Opnd.reg 5586, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 135) rfl

theorem code_3208 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3208]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5589], srcs := [PTX.Opnd.reg 5588, PTX.Opnd.reg 5587] } }) :=
  codeSlice_at shardCode_ok (i := 136) rfl

theorem code_3209 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3209]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1993],
          srcs := [PTX.Opnd.reg 5589] } }) :=
  codeSlice_at shardCode_ok (i := 137) rfl

theorem code_3210 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3210]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5590],
          srcs := [PTX.Opnd.reg 1997] } }) :=
  codeSlice_at shardCode_ok (i := 138) rfl

theorem code_3211 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3211]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5591],
          srcs := [PTX.Opnd.reg 1998] } }) :=
  codeSlice_at shardCode_ok (i := 139) rfl

theorem code_3212 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3212]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5592], srcs := [PTX.Opnd.reg 5590, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 140) rfl

theorem code_3213 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3213]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5593], srcs := [PTX.Opnd.reg 5592, PTX.Opnd.reg 5591] } }) :=
  codeSlice_at shardCode_ok (i := 141) rfl

theorem code_3214 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3214]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1996],
          srcs := [PTX.Opnd.reg 5593] } }) :=
  codeSlice_at shardCode_ok (i := 142) rfl

theorem code_3215 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3215]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2554], srcs := [PTX.Opnd.reg 2449, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 143) rfl

theorem code_3216 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3216]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2555], srcs := [PTX.Opnd.reg 2450, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 144) rfl

theorem code_3217 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3217]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4589],
          srcs := [PTX.Opnd.reg 2554, PTX.Opnd.reg 2555] } }) :=
  codeSlice_at shardCode_ok (i := 145) rfl

theorem code_3218 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3218]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4590],
          srcs := [PTX.Opnd.reg 4589, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 146) rfl

theorem code_3219 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3219]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2000, some 2003], srcs := [PTX.Opnd.reg 4590] } }) :=
  codeSlice_at shardCode_ok (i := 147) rfl

theorem code_3220 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3220]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4591],
          srcs := [PTX.Opnd.reg 4590, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 148) rfl

theorem code_3221 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3221]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4592],
          srcs := [PTX.Opnd.reg 4589, PTX.Opnd.reg 4591] } }) :=
  codeSlice_at shardCode_ok (i := 149) rfl

theorem code_3222 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3222]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4593],
          srcs := [PTX.Opnd.reg 4569, PTX.Opnd.reg 4592, PTX.Opnd.reg 4568] } }) :=
  codeSlice_at shardCode_ok (i := 150) rfl

theorem code_3223 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3223]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4594],
          srcs := [PTX.Opnd.reg 4593, PTX.Opnd.reg 4592, PTX.Opnd.reg 4571] } }) :=
  codeSlice_at shardCode_ok (i := 151) rfl

theorem code_3224 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3224]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4595],
          srcs := [PTX.Opnd.reg 4594, PTX.Opnd.reg 4592, PTX.Opnd.reg 4573] } }) :=
  codeSlice_at shardCode_ok (i := 152) rfl

theorem code_3225 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3225]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2001, some 2004], srcs := [PTX.Opnd.reg 4595] } }) :=
  codeSlice_at shardCode_ok (i := 153) rfl

theorem code_3226 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3226]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5594],
          srcs := [PTX.Opnd.reg 2000] } }) :=
  codeSlice_at shardCode_ok (i := 154) rfl

theorem code_3227 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3227]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5595],
          srcs := [PTX.Opnd.reg 2001] } }) :=
  codeSlice_at shardCode_ok (i := 155) rfl

theorem code_3228 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3228]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5596], srcs := [PTX.Opnd.reg 5594, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 156) rfl

theorem code_3229 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3229]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5597], srcs := [PTX.Opnd.reg 5596, PTX.Opnd.reg 5595] } }) :=
  codeSlice_at shardCode_ok (i := 157) rfl

theorem code_3230 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3230]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1999],
          srcs := [PTX.Opnd.reg 5597] } }) :=
  codeSlice_at shardCode_ok (i := 158) rfl

theorem code_3231 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3231]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5598],
          srcs := [PTX.Opnd.reg 2003] } }) :=
  codeSlice_at shardCode_ok (i := 159) rfl

theorem code_3232 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3232]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5599],
          srcs := [PTX.Opnd.reg 2004] } }) :=
  codeSlice_at shardCode_ok (i := 160) rfl

theorem code_3233 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3233]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5600], srcs := [PTX.Opnd.reg 5598, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 161) rfl

theorem code_3234 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3234]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5601], srcs := [PTX.Opnd.reg 5600, PTX.Opnd.reg 5599] } }) :=
  codeSlice_at shardCode_ok (i := 162) rfl

theorem code_3235 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3235]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2002],
          srcs := [PTX.Opnd.reg 5601] } }) :=
  codeSlice_at shardCode_ok (i := 163) rfl

theorem code_3236 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3236]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 558], srcs := [PTX.Opnd.reg 2451] } }) :=
  codeSlice_at shardCode_ok (i := 164) rfl

theorem code_3237 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3237]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 559], srcs := [PTX.Opnd.reg 2452] } }) :=
  codeSlice_at shardCode_ok (i := 165) rfl

theorem code_3238 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3238]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 560], srcs := [PTX.Opnd.reg 2453] } }) :=
  codeSlice_at shardCode_ok (i := 166) rfl

theorem code_3239 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3239]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 561], srcs := [PTX.Opnd.reg 2454] } }) :=
  codeSlice_at shardCode_ok (i := 167) rfl

theorem code_3240 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3240]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 562], srcs := [PTX.Opnd.reg 2455] } }) :=
  codeSlice_at shardCode_ok (i := 168) rfl

theorem code_3241 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3241]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 563], srcs := [PTX.Opnd.reg 2456] } }) :=
  codeSlice_at shardCode_ok (i := 169) rfl

theorem code_3242 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3242]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2556], srcs := [PTX.Opnd.reg 2457, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 170) rfl

theorem code_3243 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3243]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2557], srcs := [PTX.Opnd.reg 2458, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 171) rfl

theorem code_3244 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3244]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4596],
          srcs := [PTX.Opnd.reg 2556, PTX.Opnd.reg 2557] } }) :=
  codeSlice_at shardCode_ok (i := 172) rfl

theorem code_3245 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3245]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4597],
          srcs := [PTX.Opnd.reg 4596, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 173) rfl

theorem code_3246 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3246]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2006, some 2009], srcs := [PTX.Opnd.reg 4597] } }) :=
  codeSlice_at shardCode_ok (i := 174) rfl

theorem code_3247 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3247]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4598],
          srcs := [PTX.Opnd.reg 4597, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 175) rfl

theorem code_3248 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3248]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4599],
          srcs := [PTX.Opnd.reg 4596, PTX.Opnd.reg 4598] } }) :=
  codeSlice_at shardCode_ok (i := 176) rfl

theorem code_3249 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3249]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4600],
          srcs := [PTX.Opnd.reg 4569, PTX.Opnd.reg 4599, PTX.Opnd.reg 4568] } }) :=
  codeSlice_at shardCode_ok (i := 177) rfl

theorem code_3250 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3250]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4601],
          srcs := [PTX.Opnd.reg 4600, PTX.Opnd.reg 4599, PTX.Opnd.reg 4571] } }) :=
  codeSlice_at shardCode_ok (i := 178) rfl

theorem code_3251 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3251]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4602],
          srcs := [PTX.Opnd.reg 4601, PTX.Opnd.reg 4599, PTX.Opnd.reg 4573] } }) :=
  codeSlice_at shardCode_ok (i := 179) rfl

theorem code_3252 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3252]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2007, some 2010], srcs := [PTX.Opnd.reg 4602] } }) :=
  codeSlice_at shardCode_ok (i := 180) rfl

theorem code_3253 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3253]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5602],
          srcs := [PTX.Opnd.reg 2006] } }) :=
  codeSlice_at shardCode_ok (i := 181) rfl

theorem code_3254 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3254]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5603],
          srcs := [PTX.Opnd.reg 2007] } }) :=
  codeSlice_at shardCode_ok (i := 182) rfl

theorem code_3255 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3255]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5604], srcs := [PTX.Opnd.reg 5602, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 183) rfl

theorem code_3256 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3256]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5605], srcs := [PTX.Opnd.reg 5604, PTX.Opnd.reg 5603] } }) :=
  codeSlice_at shardCode_ok (i := 184) rfl

theorem code_3257 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3257]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2005],
          srcs := [PTX.Opnd.reg 5605] } }) :=
  codeSlice_at shardCode_ok (i := 185) rfl

theorem code_3258 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3258]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5606],
          srcs := [PTX.Opnd.reg 2009] } }) :=
  codeSlice_at shardCode_ok (i := 186) rfl

theorem code_3259 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3259]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5607],
          srcs := [PTX.Opnd.reg 2010] } }) :=
  codeSlice_at shardCode_ok (i := 187) rfl

theorem code_3260 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3260]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5608], srcs := [PTX.Opnd.reg 5606, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 188) rfl

theorem code_3261 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3261]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5609], srcs := [PTX.Opnd.reg 5608, PTX.Opnd.reg 5607] } }) :=
  codeSlice_at shardCode_ok (i := 189) rfl

theorem code_3262 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3262]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2008],
          srcs := [PTX.Opnd.reg 5609] } }) :=
  codeSlice_at shardCode_ok (i := 190) rfl

theorem code_3263 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3263]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2558], srcs := [PTX.Opnd.reg 2459, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 191) rfl

theorem code_3264 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3264]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2559], srcs := [PTX.Opnd.reg 2460, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 192) rfl

theorem code_3265 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3265]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4603],
          srcs := [PTX.Opnd.reg 2558, PTX.Opnd.reg 2559] } }) :=
  codeSlice_at shardCode_ok (i := 193) rfl

theorem code_3266 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3266]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4604],
          srcs := [PTX.Opnd.reg 4603, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 194) rfl

theorem code_3267 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3267]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2012, some 2015], srcs := [PTX.Opnd.reg 4604] } }) :=
  codeSlice_at shardCode_ok (i := 195) rfl

theorem code_3268 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3268]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4605],
          srcs := [PTX.Opnd.reg 4604, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 196) rfl

theorem code_3269 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3269]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4606],
          srcs := [PTX.Opnd.reg 4603, PTX.Opnd.reg 4605] } }) :=
  codeSlice_at shardCode_ok (i := 197) rfl

theorem code_3270 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3270]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4607],
          srcs := [PTX.Opnd.reg 4569, PTX.Opnd.reg 4606, PTX.Opnd.reg 4568] } }) :=
  codeSlice_at shardCode_ok (i := 198) rfl

theorem code_3271 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3271]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4608],
          srcs := [PTX.Opnd.reg 4607, PTX.Opnd.reg 4606, PTX.Opnd.reg 4571] } }) :=
  codeSlice_at shardCode_ok (i := 199) rfl

theorem code_3272 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3272]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4609],
          srcs := [PTX.Opnd.reg 4608, PTX.Opnd.reg 4606, PTX.Opnd.reg 4573] } }) :=
  codeSlice_at shardCode_ok (i := 200) rfl

theorem code_3273 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3273]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2013, some 2016], srcs := [PTX.Opnd.reg 4609] } }) :=
  codeSlice_at shardCode_ok (i := 201) rfl

theorem code_3274 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3274]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5610],
          srcs := [PTX.Opnd.reg 2012] } }) :=
  codeSlice_at shardCode_ok (i := 202) rfl

theorem code_3275 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3275]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5611],
          srcs := [PTX.Opnd.reg 2013] } }) :=
  codeSlice_at shardCode_ok (i := 203) rfl

theorem code_3276 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3276]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5612], srcs := [PTX.Opnd.reg 5610, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 204) rfl

theorem code_3277 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3277]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5613], srcs := [PTX.Opnd.reg 5612, PTX.Opnd.reg 5611] } }) :=
  codeSlice_at shardCode_ok (i := 205) rfl

theorem code_3278 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3278]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2011],
          srcs := [PTX.Opnd.reg 5613] } }) :=
  codeSlice_at shardCode_ok (i := 206) rfl

theorem code_3279 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3279]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5614],
          srcs := [PTX.Opnd.reg 2015] } }) :=
  codeSlice_at shardCode_ok (i := 207) rfl

theorem code_3280 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3280]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5615],
          srcs := [PTX.Opnd.reg 2016] } }) :=
  codeSlice_at shardCode_ok (i := 208) rfl

theorem code_3281 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3281]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5616], srcs := [PTX.Opnd.reg 5614, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 209) rfl

theorem code_3282 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3282]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5617], srcs := [PTX.Opnd.reg 5616, PTX.Opnd.reg 5615] } }) :=
  codeSlice_at shardCode_ok (i := 210) rfl

theorem code_3283 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3283]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2014],
          srcs := [PTX.Opnd.reg 5617] } }) :=
  codeSlice_at shardCode_ok (i := 211) rfl

theorem code_3284 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3284]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 564], srcs := [PTX.Opnd.reg 2461] } }) :=
  codeSlice_at shardCode_ok (i := 212) rfl

theorem code_3285 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3285]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 565], srcs := [PTX.Opnd.reg 2462] } }) :=
  codeSlice_at shardCode_ok (i := 213) rfl

theorem code_3286 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3286]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2560, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 2002, PTX.Opnd.reg 1999] } }) :=
  codeSlice_at shardCode_ok (i := 214) rfl

theorem code_3287 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3287]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2561, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1996, PTX.Opnd.reg 1993] } }) :=
  codeSlice_at shardCode_ok (i := 215) rfl

theorem code_3288 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3288]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4610],
          srcs := [PTX.Opnd.reg 2561, PTX.Opnd.reg 2560] } }) :=
  codeSlice_at shardCode_ok (i := 216) rfl

theorem code_3289 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3289]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2562, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1984, PTX.Opnd.reg 1981] } }) :=
  codeSlice_at shardCode_ok (i := 217) rfl

theorem code_3290 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3290]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2563, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 551, PTX.Opnd.reg 550] } }) :=
  codeSlice_at shardCode_ok (i := 218) rfl

theorem code_3291 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3291]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4611],
          srcs := [PTX.Opnd.reg 2563, PTX.Opnd.reg 2562] } }) :=
  codeSlice_at shardCode_ok (i := 219) rfl

theorem code_3292 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3292]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2564, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1990, PTX.Opnd.reg 1987] } }) :=
  codeSlice_at shardCode_ok (i := 220) rfl

theorem code_3293 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3293]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2565, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 553, PTX.Opnd.reg 552] } }) :=
  codeSlice_at shardCode_ok (i := 221) rfl

theorem code_3294 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3294]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4612],
          srcs := [PTX.Opnd.reg 2564, PTX.Opnd.reg 2565] } }) :=
  codeSlice_at shardCode_ok (i := 222) rfl

theorem code_3295 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3295]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2566, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 2008, PTX.Opnd.reg 2005] } }) :=
  codeSlice_at shardCode_ok (i := 223) rfl

theorem code_3296 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3296]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2567, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 563, PTX.Opnd.reg 562] } }) :=
  codeSlice_at shardCode_ok (i := 224) rfl

theorem code_3297 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3297]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4613],
          srcs := [PTX.Opnd.reg 2567, PTX.Opnd.reg 2566] } }) :=
  codeSlice_at shardCode_ok (i := 225) rfl

theorem code_3298 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3298]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2568, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 2014, PTX.Opnd.reg 2011] } }) :=
  codeSlice_at shardCode_ok (i := 226) rfl

theorem code_3299 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3299]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2569, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 565, PTX.Opnd.reg 564] } }) :=
  codeSlice_at shardCode_ok (i := 227) rfl

theorem code_3300 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3300]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4614],
          srcs := [PTX.Opnd.reg 2568, PTX.Opnd.reg 2569] } }) :=
  codeSlice_at shardCode_ok (i := 228) rfl

theorem code_3301 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3301]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2570, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 549, PTX.Opnd.reg 548] } }) :=
  codeSlice_at shardCode_ok (i := 229) rfl

theorem code_3302 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3302]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2571, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 547, PTX.Opnd.reg 546] } }) :=
  codeSlice_at shardCode_ok (i := 230) rfl

theorem code_3303 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3303]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4615],
          srcs := [PTX.Opnd.reg 2571, PTX.Opnd.reg 2570] } }) :=
  codeSlice_at shardCode_ok (i := 231) rfl

theorem code_3304 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3304]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2572, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 557, PTX.Opnd.reg 556] } }) :=
  codeSlice_at shardCode_ok (i := 232) rfl

theorem code_3305 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3305]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2573, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 555, PTX.Opnd.reg 554] } }) :=
  codeSlice_at shardCode_ok (i := 233) rfl

theorem code_3306 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3306]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4616],
          srcs := [PTX.Opnd.reg 2573, PTX.Opnd.reg 2572] } }) :=
  codeSlice_at shardCode_ok (i := 234) rfl

theorem code_3307 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3307]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2574, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 561, PTX.Opnd.reg 560] } }) :=
  codeSlice_at shardCode_ok (i := 235) rfl

theorem code_3308 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3308]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2575, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 559, PTX.Opnd.reg 558] } }) :=
  codeSlice_at shardCode_ok (i := 236) rfl

theorem code_3309 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3309]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4617],
          srcs := [PTX.Opnd.reg 2575, PTX.Opnd.reg 2574] } }) :=
  codeSlice_at shardCode_ok (i := 237) rfl

theorem code_3310 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3310]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 566], srcs := [PTX.Opnd.reg 2463] } }) :=
  codeSlice_at shardCode_ok (i := 238) rfl

theorem code_3311 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3311]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 567], srcs := [PTX.Opnd.reg 2464] } }) :=
  codeSlice_at shardCode_ok (i := 239) rfl

theorem code_3312 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3312]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 568], srcs := [PTX.Opnd.reg 2465] } }) :=
  codeSlice_at shardCode_ok (i := 240) rfl

theorem code_3313 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3313]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 569], srcs := [PTX.Opnd.reg 2466] } }) :=
  codeSlice_at shardCode_ok (i := 241) rfl

theorem code_3314 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3314]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 570], srcs := [PTX.Opnd.reg 2467] } }) :=
  codeSlice_at shardCode_ok (i := 242) rfl

theorem code_3315 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3315]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 571], srcs := [PTX.Opnd.reg 2468] } }) :=
  codeSlice_at shardCode_ok (i := 243) rfl

theorem code_3316 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3316]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2576], srcs := [PTX.Opnd.reg 2469, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 244) rfl

theorem code_3317 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3317]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2577], srcs := [PTX.Opnd.reg 2470, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 245) rfl

theorem code_3318 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3318]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4618],
          srcs := [PTX.Opnd.reg 2576, PTX.Opnd.reg 2577] } }) :=
  codeSlice_at shardCode_ok (i := 246) rfl

theorem code_3319 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3319]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4619],
          srcs := [PTX.Opnd.reg 4618, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 247) rfl

theorem code_3320 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3320]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2018, some 2021], srcs := [PTX.Opnd.reg 4619] } }) :=
  codeSlice_at shardCode_ok (i := 248) rfl

theorem code_3321 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3321]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4620],
          srcs := [PTX.Opnd.reg 4619, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 249) rfl

theorem code_3322 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3322]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4621],
          srcs := [PTX.Opnd.reg 4618, PTX.Opnd.reg 4620] } }) :=
  codeSlice_at shardCode_ok (i := 250) rfl

theorem code_3323 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3323]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4622],
          srcs := [PTX.Opnd.reg 4569, PTX.Opnd.reg 4621, PTX.Opnd.reg 4568] } }) :=
  codeSlice_at shardCode_ok (i := 251) rfl

theorem code_3324 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3324]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4623],
          srcs := [PTX.Opnd.reg 4622, PTX.Opnd.reg 4621, PTX.Opnd.reg 4571] } }) :=
  codeSlice_at shardCode_ok (i := 252) rfl

theorem code_3325 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3325]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4624],
          srcs := [PTX.Opnd.reg 4623, PTX.Opnd.reg 4621, PTX.Opnd.reg 4573] } }) :=
  codeSlice_at shardCode_ok (i := 253) rfl

theorem code_3326 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3326]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2019, some 2022], srcs := [PTX.Opnd.reg 4624] } }) :=
  codeSlice_at shardCode_ok (i := 254) rfl

theorem code_3327 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3327]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5618],
          srcs := [PTX.Opnd.reg 2018] } }) :=
  codeSlice_at shardCode_ok (i := 255) rfl

theorem code_3328 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3328]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5619],
          srcs := [PTX.Opnd.reg 2019] } }) :=
  codeSlice_at shardCode_ok (i := 256) rfl

theorem code_3329 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3329]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5620], srcs := [PTX.Opnd.reg 5618, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 257) rfl

theorem code_3330 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3330]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5621], srcs := [PTX.Opnd.reg 5620, PTX.Opnd.reg 5619] } }) :=
  codeSlice_at shardCode_ok (i := 258) rfl

theorem code_3331 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3331]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2017],
          srcs := [PTX.Opnd.reg 5621] } }) :=
  codeSlice_at shardCode_ok (i := 259) rfl

theorem code_3332 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3332]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5622],
          srcs := [PTX.Opnd.reg 2021] } }) :=
  codeSlice_at shardCode_ok (i := 260) rfl

theorem code_3333 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3333]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5623],
          srcs := [PTX.Opnd.reg 2022] } }) :=
  codeSlice_at shardCode_ok (i := 261) rfl

theorem code_3334 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3334]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5624], srcs := [PTX.Opnd.reg 5622, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 262) rfl

theorem code_3335 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3335]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5625], srcs := [PTX.Opnd.reg 5624, PTX.Opnd.reg 5623] } }) :=
  codeSlice_at shardCode_ok (i := 263) rfl

theorem code_3336 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3336]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2020],
          srcs := [PTX.Opnd.reg 5625] } }) :=
  codeSlice_at shardCode_ok (i := 264) rfl

theorem code_3337 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3337]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2578], srcs := [PTX.Opnd.reg 2471, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 265) rfl

theorem code_3338 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3338]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2579], srcs := [PTX.Opnd.reg 2472, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 266) rfl

theorem code_3339 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3339]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4625],
          srcs := [PTX.Opnd.reg 2578, PTX.Opnd.reg 2579] } }) :=
  codeSlice_at shardCode_ok (i := 267) rfl

theorem code_3340 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3340]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4626],
          srcs := [PTX.Opnd.reg 4625, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 268) rfl

theorem code_3341 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3341]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2024, some 2027], srcs := [PTX.Opnd.reg 4626] } }) :=
  codeSlice_at shardCode_ok (i := 269) rfl

theorem code_3342 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3342]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4627],
          srcs := [PTX.Opnd.reg 4626, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 270) rfl

theorem code_3343 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3343]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4628],
          srcs := [PTX.Opnd.reg 4625, PTX.Opnd.reg 4627] } }) :=
  codeSlice_at shardCode_ok (i := 271) rfl

theorem code_3344 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3344]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4629],
          srcs := [PTX.Opnd.reg 4569, PTX.Opnd.reg 4628, PTX.Opnd.reg 4568] } }) :=
  codeSlice_at shardCode_ok (i := 272) rfl

theorem code_3345 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3345]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4630],
          srcs := [PTX.Opnd.reg 4629, PTX.Opnd.reg 4628, PTX.Opnd.reg 4571] } }) :=
  codeSlice_at shardCode_ok (i := 273) rfl

theorem code_3346 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3346]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4631],
          srcs := [PTX.Opnd.reg 4630, PTX.Opnd.reg 4628, PTX.Opnd.reg 4573] } }) :=
  codeSlice_at shardCode_ok (i := 274) rfl

theorem code_3347 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3347]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2025, some 2028], srcs := [PTX.Opnd.reg 4631] } }) :=
  codeSlice_at shardCode_ok (i := 275) rfl

theorem code_3348 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3348]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5626],
          srcs := [PTX.Opnd.reg 2024] } }) :=
  codeSlice_at shardCode_ok (i := 276) rfl

theorem code_3349 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3349]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5627],
          srcs := [PTX.Opnd.reg 2025] } }) :=
  codeSlice_at shardCode_ok (i := 277) rfl

theorem code_3350 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3350]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5628], srcs := [PTX.Opnd.reg 5626, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 278) rfl

theorem code_3351 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3351]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5629], srcs := [PTX.Opnd.reg 5628, PTX.Opnd.reg 5627] } }) :=
  codeSlice_at shardCode_ok (i := 279) rfl

theorem code_3352 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3352]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2023],
          srcs := [PTX.Opnd.reg 5629] } }) :=
  codeSlice_at shardCode_ok (i := 280) rfl

theorem code_3353 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3353]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5630],
          srcs := [PTX.Opnd.reg 2027] } }) :=
  codeSlice_at shardCode_ok (i := 281) rfl

theorem code_3354 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3354]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5631],
          srcs := [PTX.Opnd.reg 2028] } }) :=
  codeSlice_at shardCode_ok (i := 282) rfl

theorem code_3355 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3355]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5632], srcs := [PTX.Opnd.reg 5630, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 283) rfl

theorem code_3356 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3356]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5633], srcs := [PTX.Opnd.reg 5632, PTX.Opnd.reg 5631] } }) :=
  codeSlice_at shardCode_ok (i := 284) rfl

theorem code_3357 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3357]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2026],
          srcs := [PTX.Opnd.reg 5633] } }) :=
  codeSlice_at shardCode_ok (i := 285) rfl

theorem code_3358 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3358]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 572], srcs := [PTX.Opnd.reg 2473] } }) :=
  codeSlice_at shardCode_ok (i := 286) rfl

theorem code_3359 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3359]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 573], srcs := [PTX.Opnd.reg 2474] } }) :=
  codeSlice_at shardCode_ok (i := 287) rfl

theorem code_3360 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3360]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 574], srcs := [PTX.Opnd.reg 2475] } }) :=
  codeSlice_at shardCode_ok (i := 288) rfl

theorem code_3361 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3361]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 575], srcs := [PTX.Opnd.reg 2476] } }) :=
  codeSlice_at shardCode_ok (i := 289) rfl

theorem code_3362 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3362]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 576], srcs := [PTX.Opnd.reg 2477] } }) :=
  codeSlice_at shardCode_ok (i := 290) rfl

theorem code_3363 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3363]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 577], srcs := [PTX.Opnd.reg 2478] } }) :=
  codeSlice_at shardCode_ok (i := 291) rfl

theorem code_3364 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3364]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2580], srcs := [PTX.Opnd.reg 2479, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 292) rfl

theorem code_3365 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3365]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2581], srcs := [PTX.Opnd.reg 2480, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 293) rfl

theorem code_3366 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3366]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4632],
          srcs := [PTX.Opnd.reg 2580, PTX.Opnd.reg 2581] } }) :=
  codeSlice_at shardCode_ok (i := 294) rfl

theorem code_3367 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3367]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4633],
          srcs := [PTX.Opnd.reg 4632, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 295) rfl

theorem code_3368 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3368]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2030, some 2033], srcs := [PTX.Opnd.reg 4633] } }) :=
  codeSlice_at shardCode_ok (i := 296) rfl

theorem code_3369 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3369]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4634],
          srcs := [PTX.Opnd.reg 4633, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 297) rfl

theorem code_3370 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3370]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4635],
          srcs := [PTX.Opnd.reg 4632, PTX.Opnd.reg 4634] } }) :=
  codeSlice_at shardCode_ok (i := 298) rfl

theorem code_3371 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3371]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4636],
          srcs := [PTX.Opnd.reg 4569, PTX.Opnd.reg 4635, PTX.Opnd.reg 4568] } }) :=
  codeSlice_at shardCode_ok (i := 299) rfl

theorem code_3372 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3372]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4637],
          srcs := [PTX.Opnd.reg 4636, PTX.Opnd.reg 4635, PTX.Opnd.reg 4571] } }) :=
  codeSlice_at shardCode_ok (i := 300) rfl

theorem code_3373 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3373]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4638],
          srcs := [PTX.Opnd.reg 4637, PTX.Opnd.reg 4635, PTX.Opnd.reg 4573] } }) :=
  codeSlice_at shardCode_ok (i := 301) rfl

theorem code_3374 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3374]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2031, some 2034], srcs := [PTX.Opnd.reg 4638] } }) :=
  codeSlice_at shardCode_ok (i := 302) rfl

theorem code_3375 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3375]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5634],
          srcs := [PTX.Opnd.reg 2030] } }) :=
  codeSlice_at shardCode_ok (i := 303) rfl

theorem code_3376 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3376]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5635],
          srcs := [PTX.Opnd.reg 2031] } }) :=
  codeSlice_at shardCode_ok (i := 304) rfl

theorem code_3377 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3377]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5636], srcs := [PTX.Opnd.reg 5634, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 305) rfl

theorem code_3378 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3378]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5637], srcs := [PTX.Opnd.reg 5636, PTX.Opnd.reg 5635] } }) :=
  codeSlice_at shardCode_ok (i := 306) rfl

theorem code_3379 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3379]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2029],
          srcs := [PTX.Opnd.reg 5637] } }) :=
  codeSlice_at shardCode_ok (i := 307) rfl

theorem code_3380 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3380]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5638],
          srcs := [PTX.Opnd.reg 2033] } }) :=
  codeSlice_at shardCode_ok (i := 308) rfl

theorem code_3381 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3381]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5639],
          srcs := [PTX.Opnd.reg 2034] } }) :=
  codeSlice_at shardCode_ok (i := 309) rfl

theorem code_3382 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3382]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5640], srcs := [PTX.Opnd.reg 5638, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 310) rfl

theorem code_3383 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3383]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5641], srcs := [PTX.Opnd.reg 5640, PTX.Opnd.reg 5639] } }) :=
  codeSlice_at shardCode_ok (i := 311) rfl

theorem code_3384 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3384]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2032],
          srcs := [PTX.Opnd.reg 5641] } }) :=
  codeSlice_at shardCode_ok (i := 312) rfl

theorem code_3385 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3385]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2582], srcs := [PTX.Opnd.reg 2481, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 313) rfl

theorem code_3386 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3386]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2583], srcs := [PTX.Opnd.reg 2482, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 314) rfl

theorem code_3387 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3387]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4639],
          srcs := [PTX.Opnd.reg 2582, PTX.Opnd.reg 2583] } }) :=
  codeSlice_at shardCode_ok (i := 315) rfl

theorem code_3388 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3388]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4640],
          srcs := [PTX.Opnd.reg 4639, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 316) rfl

theorem code_3389 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3389]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2036, some 2039], srcs := [PTX.Opnd.reg 4640] } }) :=
  codeSlice_at shardCode_ok (i := 317) rfl

theorem code_3390 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3390]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4641],
          srcs := [PTX.Opnd.reg 4640, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 318) rfl

theorem code_3391 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3391]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4642],
          srcs := [PTX.Opnd.reg 4639, PTX.Opnd.reg 4641] } }) :=
  codeSlice_at shardCode_ok (i := 319) rfl

theorem code_3392 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3392]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4643],
          srcs := [PTX.Opnd.reg 4569, PTX.Opnd.reg 4642, PTX.Opnd.reg 4568] } }) :=
  codeSlice_at shardCode_ok (i := 320) rfl

theorem code_3393 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3393]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4644],
          srcs := [PTX.Opnd.reg 4643, PTX.Opnd.reg 4642, PTX.Opnd.reg 4571] } }) :=
  codeSlice_at shardCode_ok (i := 321) rfl

theorem code_3394 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3394]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4645],
          srcs := [PTX.Opnd.reg 4644, PTX.Opnd.reg 4642, PTX.Opnd.reg 4573] } }) :=
  codeSlice_at shardCode_ok (i := 322) rfl

theorem code_3395 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3395]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2037, some 2040], srcs := [PTX.Opnd.reg 4645] } }) :=
  codeSlice_at shardCode_ok (i := 323) rfl

theorem code_3396 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3396]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5642],
          srcs := [PTX.Opnd.reg 2036] } }) :=
  codeSlice_at shardCode_ok (i := 324) rfl

theorem code_3397 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3397]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5643],
          srcs := [PTX.Opnd.reg 2037] } }) :=
  codeSlice_at shardCode_ok (i := 325) rfl

theorem code_3398 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3398]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5644], srcs := [PTX.Opnd.reg 5642, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 326) rfl

theorem code_3399 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3399]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5645], srcs := [PTX.Opnd.reg 5644, PTX.Opnd.reg 5643] } }) :=
  codeSlice_at shardCode_ok (i := 327) rfl

theorem code_3400 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3400]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2035],
          srcs := [PTX.Opnd.reg 5645] } }) :=
  codeSlice_at shardCode_ok (i := 328) rfl

theorem code_3401 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3401]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5646],
          srcs := [PTX.Opnd.reg 2039] } }) :=
  codeSlice_at shardCode_ok (i := 329) rfl

theorem code_3402 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3402]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5647],
          srcs := [PTX.Opnd.reg 2040] } }) :=
  codeSlice_at shardCode_ok (i := 330) rfl

theorem code_3403 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3403]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5648], srcs := [PTX.Opnd.reg 5646, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 331) rfl

theorem code_3404 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3404]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5649], srcs := [PTX.Opnd.reg 5648, PTX.Opnd.reg 5647] } }) :=
  codeSlice_at shardCode_ok (i := 332) rfl

theorem code_3405 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3405]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2038],
          srcs := [PTX.Opnd.reg 5649] } }) :=
  codeSlice_at shardCode_ok (i := 333) rfl

theorem code_3406 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3406]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 578], srcs := [PTX.Opnd.reg 2483] } }) :=
  codeSlice_at shardCode_ok (i := 334) rfl

theorem code_3407 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3407]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 579], srcs := [PTX.Opnd.reg 2484] } }) :=
  codeSlice_at shardCode_ok (i := 335) rfl

theorem code_3408 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3408]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 580], srcs := [PTX.Opnd.reg 2485] } }) :=
  codeSlice_at shardCode_ok (i := 336) rfl

theorem code_3409 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3409]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 581], srcs := [PTX.Opnd.reg 2486] } }) :=
  codeSlice_at shardCode_ok (i := 337) rfl

theorem code_3410 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3410]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 582], srcs := [PTX.Opnd.reg 2487] } }) :=
  codeSlice_at shardCode_ok (i := 338) rfl

theorem code_3411 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3411]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 583], srcs := [PTX.Opnd.reg 2488] } }) :=
  codeSlice_at shardCode_ok (i := 339) rfl

theorem code_3412 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3412]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2584], srcs := [PTX.Opnd.reg 2489, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 340) rfl

theorem code_3413 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3413]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2585], srcs := [PTX.Opnd.reg 2490, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 341) rfl

theorem code_3414 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3414]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4646],
          srcs := [PTX.Opnd.reg 2584, PTX.Opnd.reg 2585] } }) :=
  codeSlice_at shardCode_ok (i := 342) rfl

theorem code_3415 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3415]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4647],
          srcs := [PTX.Opnd.reg 4646, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 343) rfl

theorem code_3416 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3416]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2042, some 2045], srcs := [PTX.Opnd.reg 4647] } }) :=
  codeSlice_at shardCode_ok (i := 344) rfl

theorem code_3417 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3417]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4648],
          srcs := [PTX.Opnd.reg 4647, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 345) rfl

theorem code_3418 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3418]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4649],
          srcs := [PTX.Opnd.reg 4646, PTX.Opnd.reg 4648] } }) :=
  codeSlice_at shardCode_ok (i := 346) rfl

theorem code_3419 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3419]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4650],
          srcs := [PTX.Opnd.reg 4569, PTX.Opnd.reg 4649, PTX.Opnd.reg 4568] } }) :=
  codeSlice_at shardCode_ok (i := 347) rfl

theorem code_3420 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3420]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4651],
          srcs := [PTX.Opnd.reg 4650, PTX.Opnd.reg 4649, PTX.Opnd.reg 4571] } }) :=
  codeSlice_at shardCode_ok (i := 348) rfl

theorem code_3421 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3421]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4652],
          srcs := [PTX.Opnd.reg 4651, PTX.Opnd.reg 4649, PTX.Opnd.reg 4573] } }) :=
  codeSlice_at shardCode_ok (i := 349) rfl

theorem code_3422 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3422]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2043, some 2046], srcs := [PTX.Opnd.reg 4652] } }) :=
  codeSlice_at shardCode_ok (i := 350) rfl

theorem code_3423 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3423]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5650],
          srcs := [PTX.Opnd.reg 2042] } }) :=
  codeSlice_at shardCode_ok (i := 351) rfl

theorem code_3424 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3424]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5651],
          srcs := [PTX.Opnd.reg 2043] } }) :=
  codeSlice_at shardCode_ok (i := 352) rfl

theorem code_3425 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3425]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5652], srcs := [PTX.Opnd.reg 5650, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 353) rfl

theorem code_3426 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3426]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5653], srcs := [PTX.Opnd.reg 5652, PTX.Opnd.reg 5651] } }) :=
  codeSlice_at shardCode_ok (i := 354) rfl

theorem code_3427 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3427]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2041],
          srcs := [PTX.Opnd.reg 5653] } }) :=
  codeSlice_at shardCode_ok (i := 355) rfl

theorem code_3428 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3428]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5654],
          srcs := [PTX.Opnd.reg 2045] } }) :=
  codeSlice_at shardCode_ok (i := 356) rfl

theorem code_3429 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3429]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5655],
          srcs := [PTX.Opnd.reg 2046] } }) :=
  codeSlice_at shardCode_ok (i := 357) rfl

theorem code_3430 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3430]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5656], srcs := [PTX.Opnd.reg 5654, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 358) rfl

theorem code_3431 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3431]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5657], srcs := [PTX.Opnd.reg 5656, PTX.Opnd.reg 5655] } }) :=
  codeSlice_at shardCode_ok (i := 359) rfl

theorem code_3432 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3432]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2044],
          srcs := [PTX.Opnd.reg 5657] } }) :=
  codeSlice_at shardCode_ok (i := 360) rfl

theorem code_3433 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3433]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2586], srcs := [PTX.Opnd.reg 2491, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 361) rfl

theorem code_3434 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3434]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2587], srcs := [PTX.Opnd.reg 2492, PTX.Opnd.f32imm 3271426048] } }) :=
  codeSlice_at shardCode_ok (i := 362) rfl

theorem code_3435 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3435]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4653],
          srcs := [PTX.Opnd.reg 2586, PTX.Opnd.reg 2587] } }) :=
  codeSlice_at shardCode_ok (i := 363) rfl

theorem code_3436 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3436]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4654],
          srcs := [PTX.Opnd.reg 4653, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 364) rfl

theorem code_3437 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3437]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2048, some 2051], srcs := [PTX.Opnd.reg 4654] } }) :=
  codeSlice_at shardCode_ok (i := 365) rfl

theorem code_3438 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3438]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4655],
          srcs := [PTX.Opnd.reg 4654, PTX.Opnd.reg 4564] } }) :=
  codeSlice_at shardCode_ok (i := 366) rfl

theorem code_3439 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3439]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4656],
          srcs := [PTX.Opnd.reg 4653, PTX.Opnd.reg 4655] } }) :=
  codeSlice_at shardCode_ok (i := 367) rfl

theorem code_3440 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3440]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4657],
          srcs := [PTX.Opnd.reg 4569, PTX.Opnd.reg 4656, PTX.Opnd.reg 4568] } }) :=
  codeSlice_at shardCode_ok (i := 368) rfl

theorem code_3441 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3441]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4658],
          srcs := [PTX.Opnd.reg 4657, PTX.Opnd.reg 4656, PTX.Opnd.reg 4571] } }) :=
  codeSlice_at shardCode_ok (i := 369) rfl

theorem code_3442 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3442]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 4659],
          srcs := [PTX.Opnd.reg 4658, PTX.Opnd.reg 4656, PTX.Opnd.reg 4573] } }) :=
  codeSlice_at shardCode_ok (i := 370) rfl

theorem code_3443 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3443]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2049, some 2052], srcs := [PTX.Opnd.reg 4659] } }) :=
  codeSlice_at shardCode_ok (i := 371) rfl

theorem code_3444 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3444]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5658],
          srcs := [PTX.Opnd.reg 2048] } }) :=
  codeSlice_at shardCode_ok (i := 372) rfl

theorem code_3445 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3445]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5659],
          srcs := [PTX.Opnd.reg 2049] } }) :=
  codeSlice_at shardCode_ok (i := 373) rfl

theorem code_3446 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3446]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5660], srcs := [PTX.Opnd.reg 5658, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 374) rfl

theorem code_3447 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3447]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5661], srcs := [PTX.Opnd.reg 5660, PTX.Opnd.reg 5659] } }) :=
  codeSlice_at shardCode_ok (i := 375) rfl

theorem code_3448 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3448]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2047],
          srcs := [PTX.Opnd.reg 5661] } }) :=
  codeSlice_at shardCode_ok (i := 376) rfl

theorem code_3449 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3449]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5662],
          srcs := [PTX.Opnd.reg 2051] } }) :=
  codeSlice_at shardCode_ok (i := 377) rfl

theorem code_3450 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3450]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5663],
          srcs := [PTX.Opnd.reg 2052] } }) :=
  codeSlice_at shardCode_ok (i := 378) rfl

theorem code_3451 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3451]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5664], srcs := [PTX.Opnd.reg 5662, PTX.Opnd.imm 23] } }) :=
  codeSlice_at shardCode_ok (i := 379) rfl

theorem code_3452 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3452]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5665], srcs := [PTX.Opnd.reg 5664, PTX.Opnd.reg 5663] } }) :=
  codeSlice_at shardCode_ok (i := 380) rfl

theorem code_3453 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3453]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2050],
          srcs := [PTX.Opnd.reg 5665] } }) :=
  codeSlice_at shardCode_ok (i := 381) rfl

theorem code_3454 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3454]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 584], srcs := [PTX.Opnd.reg 2493] } }) :=
  codeSlice_at shardCode_ok (i := 382) rfl

theorem code_3455 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3455]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 585], srcs := [PTX.Opnd.reg 2494] } }) :=
  codeSlice_at shardCode_ok (i := 383) rfl

theorem code_3456 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3456]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2588, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 2038, PTX.Opnd.reg 2035] } }) :=
  codeSlice_at shardCode_ok (i := 384) rfl

theorem code_3457 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3457]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2589, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 2032, PTX.Opnd.reg 2029] } }) :=
  codeSlice_at shardCode_ok (i := 385) rfl

theorem code_3458 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3458]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4660],
          srcs := [PTX.Opnd.reg 2589, PTX.Opnd.reg 2588] } }) :=
  codeSlice_at shardCode_ok (i := 386) rfl

theorem code_3459 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3459]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2590, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 2020, PTX.Opnd.reg 2017] } }) :=
  codeSlice_at shardCode_ok (i := 387) rfl

theorem code_3460 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3460]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2591, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 571, PTX.Opnd.reg 570] } }) :=
  codeSlice_at shardCode_ok (i := 388) rfl

theorem code_3461 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3461]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4661],
          srcs := [PTX.Opnd.reg 2591, PTX.Opnd.reg 2590] } }) :=
  codeSlice_at shardCode_ok (i := 389) rfl

theorem code_3462 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3462]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2592, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 2026, PTX.Opnd.reg 2023] } }) :=
  codeSlice_at shardCode_ok (i := 390) rfl

theorem code_3463 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3463]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2593, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 573, PTX.Opnd.reg 572] } }) :=
  codeSlice_at shardCode_ok (i := 391) rfl

theorem code_3464 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3464]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4662],
          srcs := [PTX.Opnd.reg 2592, PTX.Opnd.reg 2593] } }) :=
  codeSlice_at shardCode_ok (i := 392) rfl

theorem code_3465 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3465]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2594, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 2044, PTX.Opnd.reg 2041] } }) :=
  codeSlice_at shardCode_ok (i := 393) rfl

theorem code_3466 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3466]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2595, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 583, PTX.Opnd.reg 582] } }) :=
  codeSlice_at shardCode_ok (i := 394) rfl

theorem code_3467 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3467]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4663],
          srcs := [PTX.Opnd.reg 2595, PTX.Opnd.reg 2594] } }) :=
  codeSlice_at shardCode_ok (i := 395) rfl

theorem code_3468 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3468]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2596, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 2050, PTX.Opnd.reg 2047] } }) :=
  codeSlice_at shardCode_ok (i := 396) rfl

theorem code_3469 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3469]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2597, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 585, PTX.Opnd.reg 584] } }) :=
  codeSlice_at shardCode_ok (i := 397) rfl

theorem code_3470 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3470]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4664],
          srcs := [PTX.Opnd.reg 2596, PTX.Opnd.reg 2597] } }) :=
  codeSlice_at shardCode_ok (i := 398) rfl

theorem code_3471 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3471]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2598, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 569, PTX.Opnd.reg 568] } }) :=
  codeSlice_at shardCode_ok (i := 399) rfl

theorem code_3472 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3472]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2599, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 567, PTX.Opnd.reg 566] } }) :=
  codeSlice_at shardCode_ok (i := 400) (by kernel_rfl)

theorem code_3473 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3473]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4665],
          srcs := [PTX.Opnd.reg 2599, PTX.Opnd.reg 2598] } }) :=
  codeSlice_at shardCode_ok (i := 401) (by kernel_rfl)

theorem code_3474 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3474]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2600, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 577, PTX.Opnd.reg 576] } }) :=
  codeSlice_at shardCode_ok (i := 402) (by kernel_rfl)

theorem code_3475 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3475]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2601, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 575, PTX.Opnd.reg 574] } }) :=
  codeSlice_at shardCode_ok (i := 403) (by kernel_rfl)

theorem code_3476 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3476]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4666],
          srcs := [PTX.Opnd.reg 2601, PTX.Opnd.reg 2600] } }) :=
  codeSlice_at shardCode_ok (i := 404) (by kernel_rfl)

theorem code_3477 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3477]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2602, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 581, PTX.Opnd.reg 580] } }) :=
  codeSlice_at shardCode_ok (i := 405) (by kernel_rfl)

theorem code_3478 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3478]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2603, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 579, PTX.Opnd.reg 578] } }) :=
  codeSlice_at shardCode_ok (i := 406) (by kernel_rfl)

theorem code_3479 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3479]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4667],
          srcs := [PTX.Opnd.reg 2603, PTX.Opnd.reg 2602] } }) :=
  codeSlice_at shardCode_ok (i := 407) (by kernel_rfl)

theorem code_3480 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3480]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 586], srcs := [PTX.Opnd.reg 2495] } }) :=
  codeSlice_at shardCode_ok (i := 408) (by kernel_rfl)

theorem code_3481 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3481]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 587], srcs := [PTX.Opnd.reg 2496] } }) :=
  codeSlice_at shardCode_ok (i := 409) (by kernel_rfl)

theorem code_3482 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3482]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 588], srcs := [PTX.Opnd.reg 2497] } }) :=
  codeSlice_at shardCode_ok (i := 410) (by kernel_rfl)

theorem code_3483 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3483]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 589], srcs := [PTX.Opnd.reg 2498] } }) :=
  codeSlice_at shardCode_ok (i := 411) (by kernel_rfl)

theorem code_3484 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3484]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 590], srcs := [PTX.Opnd.reg 2499] } }) :=
  codeSlice_at shardCode_ok (i := 412) (by kernel_rfl)

theorem code_3485 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3485]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 591], srcs := [PTX.Opnd.reg 2500] } }) :=
  codeSlice_at shardCode_ok (i := 413) (by kernel_rfl)

theorem code_3486 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3486]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 592], srcs := [PTX.Opnd.reg 2501] } }) :=
  codeSlice_at shardCode_ok (i := 414) (by kernel_rfl)

theorem code_3487 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3487]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 593], srcs := [PTX.Opnd.reg 2502] } }) :=
  codeSlice_at shardCode_ok (i := 415) (by kernel_rfl)

theorem code_3488 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3488]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 594], srcs := [PTX.Opnd.reg 2503] } }) :=
  codeSlice_at shardCode_ok (i := 416) (by kernel_rfl)

theorem code_3489 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3489]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 595], srcs := [PTX.Opnd.reg 2504] } }) :=
  codeSlice_at shardCode_ok (i := 417) (by kernel_rfl)

theorem code_3490 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3490]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 596], srcs := [PTX.Opnd.reg 2505] } }) :=
  codeSlice_at shardCode_ok (i := 418) (by kernel_rfl)

theorem code_3491 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3491]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 597], srcs := [PTX.Opnd.reg 2506] } }) :=
  codeSlice_at shardCode_ok (i := 419) (by kernel_rfl)

theorem code_3492 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3492]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 598], srcs := [PTX.Opnd.reg 2507] } }) :=
  codeSlice_at shardCode_ok (i := 420) (by kernel_rfl)

theorem code_3493 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3493]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 599], srcs := [PTX.Opnd.reg 2508] } }) :=
  codeSlice_at shardCode_ok (i := 421) (by kernel_rfl)

theorem code_3494 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3494]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 600], srcs := [PTX.Opnd.reg 2509] } }) :=
  codeSlice_at shardCode_ok (i := 422) (by kernel_rfl)

theorem code_3495 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3495]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 601], srcs := [PTX.Opnd.reg 2510] } }) :=
  codeSlice_at shardCode_ok (i := 423) (by kernel_rfl)

theorem code_3496 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3496]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 602], srcs := [PTX.Opnd.reg 2511] } }) :=
  codeSlice_at shardCode_ok (i := 424) (by kernel_rfl)

theorem code_3497 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3497]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 603], srcs := [PTX.Opnd.reg 2512] } }) :=
  codeSlice_at shardCode_ok (i := 425) (by kernel_rfl)

theorem code_3498 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3498]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 604], srcs := [PTX.Opnd.reg 2513] } }) :=
  codeSlice_at shardCode_ok (i := 426) (by kernel_rfl)

theorem code_3499 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3499]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 605], srcs := [PTX.Opnd.reg 2514] } }) :=
  codeSlice_at shardCode_ok (i := 427) (by kernel_rfl)

theorem code_3500 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3500]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 606], srcs := [PTX.Opnd.reg 2515] } }) :=
  codeSlice_at shardCode_ok (i := 428) (by kernel_rfl)

theorem code_3501 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3501]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 607], srcs := [PTX.Opnd.reg 2516] } }) :=
  codeSlice_at shardCode_ok (i := 429) (by kernel_rfl)

theorem code_3502 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3502]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 608], srcs := [PTX.Opnd.reg 2517] } }) :=
  codeSlice_at shardCode_ok (i := 430) (by kernel_rfl)

theorem code_3503 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3503]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 609], srcs := [PTX.Opnd.reg 2518] } }) :=
  codeSlice_at shardCode_ok (i := 431) (by kernel_rfl)

theorem code_3504 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3504]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 610], srcs := [PTX.Opnd.reg 2519] } }) :=
  codeSlice_at shardCode_ok (i := 432) (by kernel_rfl)

theorem code_3505 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3505]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 611], srcs := [PTX.Opnd.reg 2520] } }) :=
  codeSlice_at shardCode_ok (i := 433) (by kernel_rfl)

theorem code_3506 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3506]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 612], srcs := [PTX.Opnd.reg 2521] } }) :=
  codeSlice_at shardCode_ok (i := 434) (by kernel_rfl)

theorem code_3507 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3507]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 613], srcs := [PTX.Opnd.reg 2522] } }) :=
  codeSlice_at shardCode_ok (i := 435) (by kernel_rfl)

theorem code_3508 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3508]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 614], srcs := [PTX.Opnd.reg 2523] } }) :=
  codeSlice_at shardCode_ok (i := 436) (by kernel_rfl)

theorem code_3509 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3509]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 615], srcs := [PTX.Opnd.reg 2524] } }) :=
  codeSlice_at shardCode_ok (i := 437) (by kernel_rfl)

theorem code_3510 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3510]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 616], srcs := [PTX.Opnd.reg 2525] } }) :=
  codeSlice_at shardCode_ok (i := 438) (by kernel_rfl)

theorem code_3511 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3511]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 617], srcs := [PTX.Opnd.reg 2526] } }) :=
  codeSlice_at shardCode_ok (i := 439) (by kernel_rfl)

theorem code_3512 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3512]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2604, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 589, PTX.Opnd.reg 588] } }) :=
  codeSlice_at shardCode_ok (i := 440) (by kernel_rfl)

theorem code_3513 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3513]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2605, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 587, PTX.Opnd.reg 586] } }) :=
  codeSlice_at shardCode_ok (i := 441) (by kernel_rfl)

theorem code_3514 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3514]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4668],
          srcs := [PTX.Opnd.reg 2605, PTX.Opnd.reg 2604] } }) :=
  codeSlice_at shardCode_ok (i := 442) (by kernel_rfl)

theorem code_3515 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3515]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2606, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 593, PTX.Opnd.reg 592] } }) :=
  codeSlice_at shardCode_ok (i := 443) (by kernel_rfl)

theorem code_3516 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3516]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2607, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 591, PTX.Opnd.reg 590] } }) :=
  codeSlice_at shardCode_ok (i := 444) (by kernel_rfl)

theorem code_3517 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3517]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4669],
          srcs := [PTX.Opnd.reg 2607, PTX.Opnd.reg 2606] } }) :=
  codeSlice_at shardCode_ok (i := 445) (by kernel_rfl)

theorem code_3518 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3518]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2608, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 597, PTX.Opnd.reg 596] } }) :=
  codeSlice_at shardCode_ok (i := 446) (by kernel_rfl)

theorem code_3519 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3519]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2609, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 595, PTX.Opnd.reg 594] } }) :=
  codeSlice_at shardCode_ok (i := 447) (by kernel_rfl)

theorem code_3520 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3520]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4670],
          srcs := [PTX.Opnd.reg 2609, PTX.Opnd.reg 2608] } }) :=
  codeSlice_at shardCode_ok (i := 448) (by kernel_rfl)

theorem code_3521 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3521]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2610, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 601, PTX.Opnd.reg 600] } }) :=
  codeSlice_at shardCode_ok (i := 449) (by kernel_rfl)

theorem code_3522 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3522]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2611, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 599, PTX.Opnd.reg 598] } }) :=
  codeSlice_at shardCode_ok (i := 450) (by kernel_rfl)

theorem code_3523 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3523]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4671],
          srcs := [PTX.Opnd.reg 2611, PTX.Opnd.reg 2610] } }) :=
  codeSlice_at shardCode_ok (i := 451) (by kernel_rfl)

theorem code_3524 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3524]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2612, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 605, PTX.Opnd.reg 604] } }) :=
  codeSlice_at shardCode_ok (i := 452) (by kernel_rfl)

theorem code_3525 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3525]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2613, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 603, PTX.Opnd.reg 602] } }) :=
  codeSlice_at shardCode_ok (i := 453) (by kernel_rfl)

theorem code_3526 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3526]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4672],
          srcs := [PTX.Opnd.reg 2613, PTX.Opnd.reg 2612] } }) :=
  codeSlice_at shardCode_ok (i := 454) (by kernel_rfl)

theorem code_3527 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3527]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2614, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 609, PTX.Opnd.reg 608] } }) :=
  codeSlice_at shardCode_ok (i := 455) (by kernel_rfl)

theorem code_3528 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3528]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2615, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 607, PTX.Opnd.reg 606] } }) :=
  codeSlice_at shardCode_ok (i := 456) (by kernel_rfl)

theorem code_3529 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3529]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4673],
          srcs := [PTX.Opnd.reg 2615, PTX.Opnd.reg 2614] } }) :=
  codeSlice_at shardCode_ok (i := 457) (by kernel_rfl)

theorem code_3530 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3530]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2616, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 613, PTX.Opnd.reg 612] } }) :=
  codeSlice_at shardCode_ok (i := 458) (by kernel_rfl)

theorem code_3531 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3531]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2617, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 611, PTX.Opnd.reg 610] } }) :=
  codeSlice_at shardCode_ok (i := 459) (by kernel_rfl)

theorem code_3532 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3532]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4674],
          srcs := [PTX.Opnd.reg 2617, PTX.Opnd.reg 2616] } }) :=
  codeSlice_at shardCode_ok (i := 460) (by kernel_rfl)

theorem code_3533 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3533]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2618, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 617, PTX.Opnd.reg 616] } }) :=
  codeSlice_at shardCode_ok (i := 461) (by kernel_rfl)

theorem code_3534 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3534]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 2619, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 615, PTX.Opnd.reg 614] } }) :=
  codeSlice_at shardCode_ok (i := 462) (by kernel_rfl)

theorem code_3535 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3535]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4675],
          srcs := [PTX.Opnd.reg 2619, PTX.Opnd.reg 2618] } }) :=
  codeSlice_at shardCode_ok (i := 463) (by kernel_rfl)

theorem code_3536 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3536]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2620, some 2621], srcs := [PTX.Opnd.reg 4562] } }) :=
  codeSlice_at shardCode_ok (i := 464) (by kernel_rfl)

theorem code_3537 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3537]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2622, some 2623], srcs := [PTX.Opnd.reg 4561] } }) :=
  codeSlice_at shardCode_ok (i := 465) (by kernel_rfl)

theorem code_3538 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3538]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2624, some 2625], srcs := [PTX.Opnd.reg 4560] } }) :=
  codeSlice_at shardCode_ok (i := 466) (by kernel_rfl)

theorem code_3539 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3539]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2626, some 2627], srcs := [PTX.Opnd.reg 4559] } }) :=
  codeSlice_at shardCode_ok (i := 467) (by kernel_rfl)

theorem code_3540 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3540]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2628, some 2629], srcs := [PTX.Opnd.reg 4558] } }) :=
  codeSlice_at shardCode_ok (i := 468) (by kernel_rfl)

theorem code_3541 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3541]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2630, some 2631], srcs := [PTX.Opnd.reg 4557] } }) :=
  codeSlice_at shardCode_ok (i := 469) (by kernel_rfl)

theorem code_3542 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3542]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2632, some 2633], srcs := [PTX.Opnd.reg 4556] } }) :=
  codeSlice_at shardCode_ok (i := 470) (by kernel_rfl)

theorem code_3543 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3543]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2634, some 2635], srcs := [PTX.Opnd.reg 4555] } }) :=
  codeSlice_at shardCode_ok (i := 471) (by kernel_rfl)

theorem code_3544 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3544]? = some (
    { guard := none,
      op := PTX.Op.tcSt 2060 [PTX.Opnd.reg 2634, PTX.Opnd.reg 2635, PTX.Opnd.reg 2632, PTX.Opnd.reg
          2633, PTX.Opnd.reg 2630, PTX.Opnd.reg 2631, PTX.Opnd.reg 2628, PTX.Opnd.reg 2629,
          PTX.Opnd.reg 2626, PTX.Opnd.reg 2627, PTX.Opnd.reg 2624, PTX.Opnd.reg 2625, PTX.Opnd.reg
          2622, PTX.Opnd.reg 2623, PTX.Opnd.reg 2620, PTX.Opnd.reg 2621]
        (PTX.TcShape.s32x32b) }) :=
  codeTable_at siteTable_ok (i := 0) rfl

theorem code_3545 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3545]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2636, some 2637], srcs := [PTX.Opnd.reg 4610] } }) :=
  codeSlice_at shardCode_ok (i := 473) (by kernel_rfl)

theorem code_3546 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3546]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2638, some 2639], srcs := [PTX.Opnd.reg 4614] } }) :=
  codeSlice_at shardCode_ok (i := 474) (by kernel_rfl)

theorem code_3547 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3547]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2640, some 2641], srcs := [PTX.Opnd.reg 4613] } }) :=
  codeSlice_at shardCode_ok (i := 475) (by kernel_rfl)

theorem code_3548 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3548]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2642, some 2643], srcs := [PTX.Opnd.reg 4612] } }) :=
  codeSlice_at shardCode_ok (i := 476) (by kernel_rfl)

theorem code_3549 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3549]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2644, some 2645], srcs := [PTX.Opnd.reg 4611] } }) :=
  codeSlice_at shardCode_ok (i := 477) (by kernel_rfl)

theorem code_3550 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3550]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2646, some 2647], srcs := [PTX.Opnd.reg 4617] } }) :=
  codeSlice_at shardCode_ok (i := 478) (by kernel_rfl)

theorem code_3551 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3551]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2648, some 2649], srcs := [PTX.Opnd.reg 4616] } }) :=
  codeSlice_at shardCode_ok (i := 479) (by kernel_rfl)

theorem code_3552 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3552]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2650, some 2651], srcs := [PTX.Opnd.reg 4615] } }) :=
  codeSlice_at shardCode_ok (i := 480) (by kernel_rfl)

theorem code_3553 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3553]? = some (
    { guard := none,
      op := PTX.Op.tcSt 2062 [PTX.Opnd.reg 2650, PTX.Opnd.reg 2651, PTX.Opnd.reg 2644, PTX.Opnd.reg
          2645, PTX.Opnd.reg 2642, PTX.Opnd.reg 2643, PTX.Opnd.reg 2648, PTX.Opnd.reg 2649,
          PTX.Opnd.reg 2636, PTX.Opnd.reg 2637, PTX.Opnd.reg 2646, PTX.Opnd.reg 2647, PTX.Opnd.reg
          2640, PTX.Opnd.reg 2641, PTX.Opnd.reg 2638, PTX.Opnd.reg 2639]
        (PTX.TcShape.s32x32b) }) :=
  codeTable_at siteTable_ok (i := 1) rfl

theorem code_3554 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3554]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2652, some 2653], srcs := [PTX.Opnd.reg 4660] } }) :=
  codeSlice_at shardCode_ok (i := 482) (by kernel_rfl)

theorem code_3555 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3555]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2654, some 2655], srcs := [PTX.Opnd.reg 4664] } }) :=
  codeSlice_at shardCode_ok (i := 483) (by kernel_rfl)

theorem code_3556 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3556]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2656, some 2657], srcs := [PTX.Opnd.reg 4663] } }) :=
  codeSlice_at shardCode_ok (i := 484) (by kernel_rfl)

theorem code_3557 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3557]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2658, some 2659], srcs := [PTX.Opnd.reg 4662] } }) :=
  codeSlice_at shardCode_ok (i := 485) (by kernel_rfl)

theorem code_3558 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3558]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2660, some 2661], srcs := [PTX.Opnd.reg 4661] } }) :=
  codeSlice_at shardCode_ok (i := 486) (by kernel_rfl)

theorem code_3559 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3559]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2662, some 2663], srcs := [PTX.Opnd.reg 4667] } }) :=
  codeSlice_at shardCode_ok (i := 487) (by kernel_rfl)

theorem code_3560 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3560]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2664, some 2665], srcs := [PTX.Opnd.reg 4666] } }) :=
  codeSlice_at shardCode_ok (i := 488) (by kernel_rfl)

theorem code_3561 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3561]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2666, some 2667], srcs := [PTX.Opnd.reg 4665] } }) :=
  codeSlice_at shardCode_ok (i := 489) (by kernel_rfl)

theorem code_3562 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3562]? = some (
    { guard := none,
      op := PTX.Op.tcSt 2058 [PTX.Opnd.reg 2666, PTX.Opnd.reg 2667, PTX.Opnd.reg 2660, PTX.Opnd.reg
          2661, PTX.Opnd.reg 2658, PTX.Opnd.reg 2659, PTX.Opnd.reg 2664, PTX.Opnd.reg 2665,
          PTX.Opnd.reg 2652, PTX.Opnd.reg 2653, PTX.Opnd.reg 2662, PTX.Opnd.reg 2663, PTX.Opnd.reg
          2656, PTX.Opnd.reg 2657, PTX.Opnd.reg 2654, PTX.Opnd.reg 2655]
        (PTX.TcShape.s32x32b) }) :=
  codeTable_at siteTable_ok (i := 2) rfl

theorem code_3563 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3563]? = some (
    { guard := none, op := PTX.Op.tcWaitSt }) :=
  codeTable_at siteTable_ok (i := 3) rfl

theorem code_3564 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3564]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2668],
          srcs := [PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 492) (by kernel_rfl)

theorem code_3565 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3565]? = some (
    { guard := none,
      op := PTX.Op.mbarArrive 405 0 (PTX.Opnd.imm 0) (PTX.Opnd.reg 2668) true true
        (PTX.MbarScope.cta) none }) :=
  codeTable_at siteTable_ok (i := 4) rfl

theorem code_3566 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3566]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2669, some 2670], srcs := [PTX.Opnd.reg 4675] } }) :=
  codeSlice_at shardCode_ok (i := 494) (by kernel_rfl)

theorem code_3567 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3567]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2671, some 2672], srcs := [PTX.Opnd.reg 4674] } }) :=
  codeSlice_at shardCode_ok (i := 495) (by kernel_rfl)

theorem code_3568 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3568]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2673, some 2674], srcs := [PTX.Opnd.reg 4673] } }) :=
  codeSlice_at shardCode_ok (i := 496) (by kernel_rfl)

theorem code_3569 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3569]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2675, some 2676], srcs := [PTX.Opnd.reg 4672] } }) :=
  codeSlice_at shardCode_ok (i := 497) (by kernel_rfl)

theorem code_3570 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3570]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2677, some 2678], srcs := [PTX.Opnd.reg 4671] } }) :=
  codeSlice_at shardCode_ok (i := 498) (by kernel_rfl)

theorem code_3571 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3571]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2679, some 2680], srcs := [PTX.Opnd.reg 4670] } }) :=
  codeSlice_at shardCode_ok (i := 499) (by kernel_rfl)

theorem code_3572 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3572]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2681, some 2682], srcs := [PTX.Opnd.reg 4669] } }) :=
  codeSlice_at shardCode_ok (i := 500) (by kernel_rfl)

theorem code_3573 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3573]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 2683, some 2684], srcs := [PTX.Opnd.reg 4668] } }) :=
  codeSlice_at shardCode_ok (i := 501) (by kernel_rfl)

theorem code_3574 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3574]? = some (
    { guard := none,
      op := PTX.Op.tcSt 2061 [PTX.Opnd.reg 2683, PTX.Opnd.reg 2684, PTX.Opnd.reg 2681, PTX.Opnd.reg
          2682, PTX.Opnd.reg 2679, PTX.Opnd.reg 2680, PTX.Opnd.reg 2677, PTX.Opnd.reg 2678,
          PTX.Opnd.reg 2675, PTX.Opnd.reg 2676, PTX.Opnd.reg 2673, PTX.Opnd.reg 2674, PTX.Opnd.reg
          2671, PTX.Opnd.reg 2672, PTX.Opnd.reg 2669, PTX.Opnd.reg 2670]
        (PTX.TcShape.s32x32b) }) :=
  codeTable_at siteTable_ok (i := 5) rfl

theorem code_3575 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3575]? = some (
    { guard := none, op := PTX.Op.tcWaitSt }) :=
  codeTable_at siteTable_ok (i := 6) rfl

theorem code_3576 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3576]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.barWarp, ty := none, dsts := [], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 7) rfl

theorem code_3577 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3577]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 2685, some 283], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 8) rfl

theorem code_3578 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3578]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 284],
          srcs := [PTX.Opnd.reg 283] } }) :=
  codeSlice_at shardCode_ok (i := 506) (by kernel_rfl)

theorem code_3579 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3579]? = some (
    { guard := some (284, false), op := PTX.Op.bra 3582 false }) :=
  codeSlice_at shardCode_ok (i := 507) (by kernel_rfl)

theorem code_3580 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3580]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2686],
          srcs := [PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 508) (by kernel_rfl)

theorem code_3581 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3581]? = some (
    { guard := none,
      op := PTX.Op.mbarArrive 406 0 (PTX.Opnd.imm 0) (PTX.Opnd.reg 2686) true true
        (PTX.MbarScope.cta) none }) :=
  codeTable_at siteTable_ok (i := 9) rfl

theorem code_3582 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3582]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 285], srcs := [PTX.Opnd.reg 336, PTX.Opnd.imm 3] } }) :=
  codeSlice_at shardCode_ok (i := 510) (by kernel_rfl)

theorem code_3583 : PTX.Kernels.FlashAttn4Fwd.Decoded.kernel.code[3583]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 333], srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 285] } }) :=
  codeSlice_at shardCode_ok (i := 511) (by kernel_rfl)

abbrev code_tmemStore_4 := code_3544
abbrev code_tmemStore_5 := code_3553
abbrev code_tmemStore_6 := code_3562
abbrev code_tmemWait_2 := code_3563
abbrev code_mbarArrive_12 := code_3565
abbrev code_tmemStore_7 := code_3574
abbrev code_tmemWait_3 := code_3575
abbrev code_warpBar_1 := code_3576
abbrev code_elect_53 := code_3577
abbrev code_mbarArrive_13 := code_3581

end PTX.Kernels.FlashAttn4Fwd.Flow

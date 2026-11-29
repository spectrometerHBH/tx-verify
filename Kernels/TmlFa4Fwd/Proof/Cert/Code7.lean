-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Cert.Shard7

@[expose] public section

set_option linter.style.longLine false

namespace PTX.Kernels.TmlFa4Fwd.Flow
open PTX PTX.V5.Cert PTX.Kernels.TmlFa4Fwd.Proof.Shard7

theorem code_3584 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3584]? = some
    { guard := some (482, false), op := PTX.Op.bra 3591 false } :=
  codeSlice_at shardCode_ok (i := 0) rfl

theorem code_3585 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3585]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 492], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 1) rfl

theorem code_3586 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3586]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 1046],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 492] } } :=
  codeSlice_at shardCode_ok (i := 2) rfl

theorem code_3587 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3587]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 16,
          sat := false, dsts := [some 3076], srcs := [PTX.Opnd.reg 1046, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 3) rfl

theorem code_3588 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3588]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3077], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 3076] } } :=
  codeSlice_at shardCode_ok (i := 4) rfl

theorem code_3589 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3589]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 3078],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 5) rfl

theorem code_3590 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3590]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 3077 336 (PTX.Opnd.imm 0) (PTX.Opnd.reg 3078) false true
        (PTX.MbarScope.cta) (some 7894) } :=
  codeSlice_at shardCode_ok (i := 6) rfl

theorem code_3591 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3591]? = some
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
                16gmemalign16o1i64div8_0_param_14" false, off := 0 }, dsts := [some 7135],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 7) rfl

theorem code_3592 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3592]? = some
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
                16gmemalign16o1i64div8_0_param_12" false, off := 0 }, dsts := [some 7132],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 8) rfl

theorem code_3593 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3593]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3088, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 793] } } :=
  codeSlice_at shardCode_ok (i := 9) rfl

theorem code_3594 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3594]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3089, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 792] } } :=
  codeSlice_at shardCode_ok (i := 10) rfl

theorem code_3595 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3595]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7895],
          srcs := [PTX.Opnd.reg 3088, PTX.Opnd.reg 3089] } } :=
  codeSlice_at shardCode_ok (i := 11) rfl

theorem code_3596 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3596]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7896],
          srcs := [PTX.Opnd.reg 7135, PTX.Opnd.reg 7135] } } :=
  codeSlice_at shardCode_ok (i := 12) rfl

theorem code_3597 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3597]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7897],
          srcs := [PTX.Opnd.reg 7895, PTX.Opnd.reg 7896, PTX.Opnd.reg 7303] } } :=
  codeSlice_at shardCode_ok (i := 13) rfl

theorem code_3598 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3598]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3090, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 791] } } :=
  codeSlice_at shardCode_ok (i := 14) rfl

theorem code_3599 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3599]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3091, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 790] } } :=
  codeSlice_at shardCode_ok (i := 15) rfl

theorem code_3600 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3600]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7898],
          srcs := [PTX.Opnd.reg 3090, PTX.Opnd.reg 3091] } } :=
  codeSlice_at shardCode_ok (i := 16) rfl

theorem code_3601 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3601]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7899],
          srcs := [PTX.Opnd.reg 7898, PTX.Opnd.reg 7896, PTX.Opnd.reg 7304] } } :=
  codeSlice_at shardCode_ok (i := 17) rfl

theorem code_3602 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3602]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3092, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 789] } } :=
  codeSlice_at shardCode_ok (i := 18) rfl

theorem code_3603 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3603]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3093, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 788] } } :=
  codeSlice_at shardCode_ok (i := 19) rfl

theorem code_3604 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3604]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7900],
          srcs := [PTX.Opnd.reg 3092, PTX.Opnd.reg 3093] } } :=
  codeSlice_at shardCode_ok (i := 20) rfl

theorem code_3605 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3605]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7901],
          srcs := [PTX.Opnd.reg 7900, PTX.Opnd.reg 7896, PTX.Opnd.reg 7305] } } :=
  codeSlice_at shardCode_ok (i := 21) rfl

theorem code_3606 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3606]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3094, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 787] } } :=
  codeSlice_at shardCode_ok (i := 22) rfl

theorem code_3607 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3607]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3095, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 786] } } :=
  codeSlice_at shardCode_ok (i := 23) rfl

theorem code_3608 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3608]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7902],
          srcs := [PTX.Opnd.reg 3094, PTX.Opnd.reg 3095] } } :=
  codeSlice_at shardCode_ok (i := 24) rfl

theorem code_3609 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3609]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7903],
          srcs := [PTX.Opnd.reg 7902, PTX.Opnd.reg 7896, PTX.Opnd.reg 7306] } } :=
  codeSlice_at shardCode_ok (i := 25) rfl

theorem code_3610 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3610]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3096, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 801] } } :=
  codeSlice_at shardCode_ok (i := 26) rfl

theorem code_3611 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3611]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3097, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 800] } } :=
  codeSlice_at shardCode_ok (i := 27) rfl

theorem code_3612 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3612]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7904],
          srcs := [PTX.Opnd.reg 3096, PTX.Opnd.reg 3097] } } :=
  codeSlice_at shardCode_ok (i := 28) rfl

theorem code_3613 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3613]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7905],
          srcs := [PTX.Opnd.reg 7904, PTX.Opnd.reg 7896, PTX.Opnd.reg 7307] } } :=
  codeSlice_at shardCode_ok (i := 29) rfl

theorem code_3614 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3614]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3098, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 799] } } :=
  codeSlice_at shardCode_ok (i := 30) rfl

theorem code_3615 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3615]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3099, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 798] } } :=
  codeSlice_at shardCode_ok (i := 31) rfl

theorem code_3616 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3616]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7906],
          srcs := [PTX.Opnd.reg 3098, PTX.Opnd.reg 3099] } } :=
  codeSlice_at shardCode_ok (i := 32) rfl

theorem code_3617 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3617]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7907],
          srcs := [PTX.Opnd.reg 7906, PTX.Opnd.reg 7896, PTX.Opnd.reg 7308] } } :=
  codeSlice_at shardCode_ok (i := 33) rfl

theorem code_3618 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3618]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3100, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 797] } } :=
  codeSlice_at shardCode_ok (i := 34) rfl

theorem code_3619 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3619]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3101, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 796] } } :=
  codeSlice_at shardCode_ok (i := 35) rfl

theorem code_3620 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3620]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7908],
          srcs := [PTX.Opnd.reg 3100, PTX.Opnd.reg 3101] } } :=
  codeSlice_at shardCode_ok (i := 36) rfl

theorem code_3621 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3621]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7909],
          srcs := [PTX.Opnd.reg 7908, PTX.Opnd.reg 7896, PTX.Opnd.reg 7309] } } :=
  codeSlice_at shardCode_ok (i := 37) rfl

theorem code_3622 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3622]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3102, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 795] } } :=
  codeSlice_at shardCode_ok (i := 38) rfl

theorem code_3623 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3623]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3103, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 794] } } :=
  codeSlice_at shardCode_ok (i := 39) rfl

theorem code_3624 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3624]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7910],
          srcs := [PTX.Opnd.reg 3102, PTX.Opnd.reg 3103] } } :=
  codeSlice_at shardCode_ok (i := 40) rfl

theorem code_3625 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3625]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7911],
          srcs := [PTX.Opnd.reg 7910, PTX.Opnd.reg 7896, PTX.Opnd.reg 7310] } } :=
  codeSlice_at shardCode_ok (i := 41) rfl

theorem code_3626 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3626]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3104, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 809] } } :=
  codeSlice_at shardCode_ok (i := 42) rfl

theorem code_3627 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3627]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3105, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 808] } } :=
  codeSlice_at shardCode_ok (i := 43) rfl

theorem code_3628 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3628]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7912],
          srcs := [PTX.Opnd.reg 3104, PTX.Opnd.reg 3105] } } :=
  codeSlice_at shardCode_ok (i := 44) rfl

theorem code_3629 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3629]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7913],
          srcs := [PTX.Opnd.reg 7912, PTX.Opnd.reg 7896, PTX.Opnd.reg 7311] } } :=
  codeSlice_at shardCode_ok (i := 45) rfl

theorem code_3630 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3630]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3106, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 807] } } :=
  codeSlice_at shardCode_ok (i := 46) rfl

theorem code_3631 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3631]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3107, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 806] } } :=
  codeSlice_at shardCode_ok (i := 47) rfl

theorem code_3632 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3632]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7914],
          srcs := [PTX.Opnd.reg 3106, PTX.Opnd.reg 3107] } } :=
  codeSlice_at shardCode_ok (i := 48) rfl

theorem code_3633 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3633]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7915],
          srcs := [PTX.Opnd.reg 7914, PTX.Opnd.reg 7896, PTX.Opnd.reg 7312] } } :=
  codeSlice_at shardCode_ok (i := 49) rfl

theorem code_3634 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3634]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3108, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 805] } } :=
  codeSlice_at shardCode_ok (i := 50) rfl

theorem code_3635 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3635]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3109, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 804] } } :=
  codeSlice_at shardCode_ok (i := 51) rfl

theorem code_3636 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3636]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7916],
          srcs := [PTX.Opnd.reg 3108, PTX.Opnd.reg 3109] } } :=
  codeSlice_at shardCode_ok (i := 52) rfl

theorem code_3637 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3637]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7917],
          srcs := [PTX.Opnd.reg 7916, PTX.Opnd.reg 7896, PTX.Opnd.reg 7313] } } :=
  codeSlice_at shardCode_ok (i := 53) rfl

theorem code_3638 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3638]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3110, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 803] } } :=
  codeSlice_at shardCode_ok (i := 54) rfl

theorem code_3639 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3639]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3111, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 802] } } :=
  codeSlice_at shardCode_ok (i := 55) rfl

theorem code_3640 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3640]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7918],
          srcs := [PTX.Opnd.reg 3110, PTX.Opnd.reg 3111] } } :=
  codeSlice_at shardCode_ok (i := 56) rfl

theorem code_3641 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3641]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7919],
          srcs := [PTX.Opnd.reg 7918, PTX.Opnd.reg 7896, PTX.Opnd.reg 7314] } } :=
  codeSlice_at shardCode_ok (i := 57) rfl

theorem code_3642 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3642]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3112, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 817] } } :=
  codeSlice_at shardCode_ok (i := 58) rfl

theorem code_3643 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3643]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3113, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 816] } } :=
  codeSlice_at shardCode_ok (i := 59) rfl

theorem code_3644 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3644]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7920],
          srcs := [PTX.Opnd.reg 3112, PTX.Opnd.reg 3113] } } :=
  codeSlice_at shardCode_ok (i := 60) rfl

theorem code_3645 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3645]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7921],
          srcs := [PTX.Opnd.reg 7920, PTX.Opnd.reg 7896, PTX.Opnd.reg 7315] } } :=
  codeSlice_at shardCode_ok (i := 61) rfl

theorem code_3646 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3646]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3114, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 815] } } :=
  codeSlice_at shardCode_ok (i := 62) rfl

theorem code_3647 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3647]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3115, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 814] } } :=
  codeSlice_at shardCode_ok (i := 63) rfl

theorem code_3648 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3648]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7922],
          srcs := [PTX.Opnd.reg 3114, PTX.Opnd.reg 3115] } } :=
  codeSlice_at shardCode_ok (i := 64) rfl

theorem code_3649 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3649]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7923],
          srcs := [PTX.Opnd.reg 7922, PTX.Opnd.reg 7896, PTX.Opnd.reg 7316] } } :=
  codeSlice_at shardCode_ok (i := 65) rfl

theorem code_3650 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3650]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3116, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 813] } } :=
  codeSlice_at shardCode_ok (i := 66) rfl

theorem code_3651 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3651]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3117, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 812] } } :=
  codeSlice_at shardCode_ok (i := 67) rfl

theorem code_3652 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3652]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7924],
          srcs := [PTX.Opnd.reg 3116, PTX.Opnd.reg 3117] } } :=
  codeSlice_at shardCode_ok (i := 68) rfl

theorem code_3653 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3653]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7925],
          srcs := [PTX.Opnd.reg 7924, PTX.Opnd.reg 7896, PTX.Opnd.reg 7317] } } :=
  codeSlice_at shardCode_ok (i := 69) rfl

theorem code_3654 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3654]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3118, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 811] } } :=
  codeSlice_at shardCode_ok (i := 70) rfl

theorem code_3655 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3655]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3119, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 810] } } :=
  codeSlice_at shardCode_ok (i := 71) rfl

theorem code_3656 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3656]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7926],
          srcs := [PTX.Opnd.reg 3118, PTX.Opnd.reg 3119] } } :=
  codeSlice_at shardCode_ok (i := 72) rfl

theorem code_3657 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3657]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7927],
          srcs := [PTX.Opnd.reg 7926, PTX.Opnd.reg 7896, PTX.Opnd.reg 7318] } } :=
  codeSlice_at shardCode_ok (i := 73) rfl

theorem code_3658 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3658]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3120, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 825] } } :=
  codeSlice_at shardCode_ok (i := 74) rfl

theorem code_3659 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3659]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3121, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 824] } } :=
  codeSlice_at shardCode_ok (i := 75) rfl

theorem code_3660 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3660]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7928],
          srcs := [PTX.Opnd.reg 3120, PTX.Opnd.reg 3121] } } :=
  codeSlice_at shardCode_ok (i := 76) rfl

theorem code_3661 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3661]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7929],
          srcs := [PTX.Opnd.reg 7928, PTX.Opnd.reg 7896, PTX.Opnd.reg 7319] } } :=
  codeSlice_at shardCode_ok (i := 77) rfl

theorem code_3662 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3662]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3122, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 823] } } :=
  codeSlice_at shardCode_ok (i := 78) rfl

theorem code_3663 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3663]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3123, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 822] } } :=
  codeSlice_at shardCode_ok (i := 79) rfl

theorem code_3664 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3664]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7930],
          srcs := [PTX.Opnd.reg 3122, PTX.Opnd.reg 3123] } } :=
  codeSlice_at shardCode_ok (i := 80) rfl

theorem code_3665 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3665]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7931],
          srcs := [PTX.Opnd.reg 7930, PTX.Opnd.reg 7896, PTX.Opnd.reg 7320] } } :=
  codeSlice_at shardCode_ok (i := 81) rfl

theorem code_3666 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3666]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3124, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 821] } } :=
  codeSlice_at shardCode_ok (i := 82) rfl

theorem code_3667 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3667]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3125, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 820] } } :=
  codeSlice_at shardCode_ok (i := 83) rfl

theorem code_3668 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3668]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7932],
          srcs := [PTX.Opnd.reg 3124, PTX.Opnd.reg 3125] } } :=
  codeSlice_at shardCode_ok (i := 84) rfl

theorem code_3669 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3669]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7933],
          srcs := [PTX.Opnd.reg 7932, PTX.Opnd.reg 7896, PTX.Opnd.reg 7321] } } :=
  codeSlice_at shardCode_ok (i := 85) rfl

theorem code_3670 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3670]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3126, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 819] } } :=
  codeSlice_at shardCode_ok (i := 86) rfl

theorem code_3671 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3671]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3127, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 818] } } :=
  codeSlice_at shardCode_ok (i := 87) rfl

theorem code_3672 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3672]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7934],
          srcs := [PTX.Opnd.reg 3126, PTX.Opnd.reg 3127] } } :=
  codeSlice_at shardCode_ok (i := 88) rfl

theorem code_3673 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3673]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7935],
          srcs := [PTX.Opnd.reg 7934, PTX.Opnd.reg 7896, PTX.Opnd.reg 7322] } } :=
  codeSlice_at shardCode_ok (i := 89) rfl

theorem code_3674 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3674]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3128, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 833] } } :=
  codeSlice_at shardCode_ok (i := 90) rfl

theorem code_3675 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3675]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3129, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 832] } } :=
  codeSlice_at shardCode_ok (i := 91) rfl

theorem code_3676 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3676]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7936],
          srcs := [PTX.Opnd.reg 3128, PTX.Opnd.reg 3129] } } :=
  codeSlice_at shardCode_ok (i := 92) rfl

theorem code_3677 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3677]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7937],
          srcs := [PTX.Opnd.reg 7936, PTX.Opnd.reg 7896, PTX.Opnd.reg 7323] } } :=
  codeSlice_at shardCode_ok (i := 93) rfl

theorem code_3678 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3678]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3130, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 831] } } :=
  codeSlice_at shardCode_ok (i := 94) rfl

theorem code_3679 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3679]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3131, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 830] } } :=
  codeSlice_at shardCode_ok (i := 95) rfl

theorem code_3680 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3680]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7938],
          srcs := [PTX.Opnd.reg 3130, PTX.Opnd.reg 3131] } } :=
  codeSlice_at shardCode_ok (i := 96) rfl

theorem code_3681 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3681]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7939],
          srcs := [PTX.Opnd.reg 7938, PTX.Opnd.reg 7896, PTX.Opnd.reg 7324] } } :=
  codeSlice_at shardCode_ok (i := 97) rfl

theorem code_3682 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3682]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3132, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 829] } } :=
  codeSlice_at shardCode_ok (i := 98) rfl

theorem code_3683 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3683]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3133, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 828] } } :=
  codeSlice_at shardCode_ok (i := 99) rfl

theorem code_3684 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3684]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7940],
          srcs := [PTX.Opnd.reg 3132, PTX.Opnd.reg 3133] } } :=
  codeSlice_at shardCode_ok (i := 100) rfl

theorem code_3685 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3685]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7941],
          srcs := [PTX.Opnd.reg 7940, PTX.Opnd.reg 7896, PTX.Opnd.reg 7325] } } :=
  codeSlice_at shardCode_ok (i := 101) rfl

theorem code_3686 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3686]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3134, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 827] } } :=
  codeSlice_at shardCode_ok (i := 102) rfl

theorem code_3687 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3687]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3135, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 826] } } :=
  codeSlice_at shardCode_ok (i := 103) rfl

theorem code_3688 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3688]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7942],
          srcs := [PTX.Opnd.reg 3134, PTX.Opnd.reg 3135] } } :=
  codeSlice_at shardCode_ok (i := 104) rfl

theorem code_3689 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3689]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7943],
          srcs := [PTX.Opnd.reg 7942, PTX.Opnd.reg 7896, PTX.Opnd.reg 7326] } } :=
  codeSlice_at shardCode_ok (i := 105) rfl

theorem code_3690 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3690]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3136, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 841] } } :=
  codeSlice_at shardCode_ok (i := 106) rfl

theorem code_3691 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3691]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3137, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 840] } } :=
  codeSlice_at shardCode_ok (i := 107) rfl

theorem code_3692 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3692]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7944],
          srcs := [PTX.Opnd.reg 3136, PTX.Opnd.reg 3137] } } :=
  codeSlice_at shardCode_ok (i := 108) rfl

theorem code_3693 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3693]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7945],
          srcs := [PTX.Opnd.reg 7944, PTX.Opnd.reg 7896, PTX.Opnd.reg 7327] } } :=
  codeSlice_at shardCode_ok (i := 109) rfl

theorem code_3694 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3694]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3138, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 839] } } :=
  codeSlice_at shardCode_ok (i := 110) rfl

theorem code_3695 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3695]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3139, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 838] } } :=
  codeSlice_at shardCode_ok (i := 111) rfl

theorem code_3696 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3696]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7946],
          srcs := [PTX.Opnd.reg 3138, PTX.Opnd.reg 3139] } } :=
  codeSlice_at shardCode_ok (i := 112) rfl

theorem code_3697 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3697]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7947],
          srcs := [PTX.Opnd.reg 7946, PTX.Opnd.reg 7896, PTX.Opnd.reg 7328] } } :=
  codeSlice_at shardCode_ok (i := 113) rfl

theorem code_3698 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3698]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3140, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 837] } } :=
  codeSlice_at shardCode_ok (i := 114) rfl

theorem code_3699 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3699]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3141, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 836] } } :=
  codeSlice_at shardCode_ok (i := 115) rfl

theorem code_3700 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3700]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7948],
          srcs := [PTX.Opnd.reg 3140, PTX.Opnd.reg 3141] } } :=
  codeSlice_at shardCode_ok (i := 116) rfl

theorem code_3701 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3701]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7949],
          srcs := [PTX.Opnd.reg 7948, PTX.Opnd.reg 7896, PTX.Opnd.reg 7329] } } :=
  codeSlice_at shardCode_ok (i := 117) rfl

theorem code_3702 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3702]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3142, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 835] } } :=
  codeSlice_at shardCode_ok (i := 118) rfl

theorem code_3703 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3703]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3143, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 834] } } :=
  codeSlice_at shardCode_ok (i := 119) rfl

theorem code_3704 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3704]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7950],
          srcs := [PTX.Opnd.reg 3142, PTX.Opnd.reg 3143] } } :=
  codeSlice_at shardCode_ok (i := 120) rfl

theorem code_3705 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3705]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7951],
          srcs := [PTX.Opnd.reg 7950, PTX.Opnd.reg 7896, PTX.Opnd.reg 7330] } } :=
  codeSlice_at shardCode_ok (i := 121) rfl

theorem code_3706 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3706]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3144, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 849] } } :=
  codeSlice_at shardCode_ok (i := 122) rfl

theorem code_3707 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3707]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3145, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 848] } } :=
  codeSlice_at shardCode_ok (i := 123) rfl

theorem code_3708 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3708]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7952],
          srcs := [PTX.Opnd.reg 3144, PTX.Opnd.reg 3145] } } :=
  codeSlice_at shardCode_ok (i := 124) rfl

theorem code_3709 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3709]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7953],
          srcs := [PTX.Opnd.reg 7952, PTX.Opnd.reg 7896, PTX.Opnd.reg 7331] } } :=
  codeSlice_at shardCode_ok (i := 125) rfl

theorem code_3710 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3710]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3146, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 847] } } :=
  codeSlice_at shardCode_ok (i := 126) rfl

theorem code_3711 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3711]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3147, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 846] } } :=
  codeSlice_at shardCode_ok (i := 127) rfl

theorem code_3712 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3712]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7954],
          srcs := [PTX.Opnd.reg 3146, PTX.Opnd.reg 3147] } } :=
  codeSlice_at shardCode_ok (i := 128) rfl

theorem code_3713 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3713]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7955],
          srcs := [PTX.Opnd.reg 7954, PTX.Opnd.reg 7896, PTX.Opnd.reg 7332] } } :=
  codeSlice_at shardCode_ok (i := 129) rfl

theorem code_3714 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3714]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3148, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 845] } } :=
  codeSlice_at shardCode_ok (i := 130) rfl

theorem code_3715 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3715]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3149, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 844] } } :=
  codeSlice_at shardCode_ok (i := 131) rfl

theorem code_3716 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3716]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7956],
          srcs := [PTX.Opnd.reg 3148, PTX.Opnd.reg 3149] } } :=
  codeSlice_at shardCode_ok (i := 132) rfl

theorem code_3717 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3717]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7957],
          srcs := [PTX.Opnd.reg 7956, PTX.Opnd.reg 7896, PTX.Opnd.reg 7333] } } :=
  codeSlice_at shardCode_ok (i := 133) rfl

theorem code_3718 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3718]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3150, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 843] } } :=
  codeSlice_at shardCode_ok (i := 134) rfl

theorem code_3719 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3719]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3151, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 842] } } :=
  codeSlice_at shardCode_ok (i := 135) rfl

theorem code_3720 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3720]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7958],
          srcs := [PTX.Opnd.reg 3150, PTX.Opnd.reg 3151] } } :=
  codeSlice_at shardCode_ok (i := 136) rfl

theorem code_3721 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3721]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7959],
          srcs := [PTX.Opnd.reg 7958, PTX.Opnd.reg 7896, PTX.Opnd.reg 7334] } } :=
  codeSlice_at shardCode_ok (i := 137) rfl

theorem code_3722 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3722]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3152, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 857] } } :=
  codeSlice_at shardCode_ok (i := 138) rfl

theorem code_3723 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3723]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3153, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 856] } } :=
  codeSlice_at shardCode_ok (i := 139) rfl

theorem code_3724 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3724]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7960],
          srcs := [PTX.Opnd.reg 3152, PTX.Opnd.reg 3153] } } :=
  codeSlice_at shardCode_ok (i := 140) rfl

theorem code_3725 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3725]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7961],
          srcs := [PTX.Opnd.reg 7960, PTX.Opnd.reg 7896, PTX.Opnd.reg 7335] } } :=
  codeSlice_at shardCode_ok (i := 141) rfl

theorem code_3726 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3726]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3154, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 855] } } :=
  codeSlice_at shardCode_ok (i := 142) rfl

theorem code_3727 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3727]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3155, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 854] } } :=
  codeSlice_at shardCode_ok (i := 143) rfl

theorem code_3728 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3728]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7962],
          srcs := [PTX.Opnd.reg 3154, PTX.Opnd.reg 3155] } } :=
  codeSlice_at shardCode_ok (i := 144) rfl

theorem code_3729 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3729]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7963],
          srcs := [PTX.Opnd.reg 7962, PTX.Opnd.reg 7896, PTX.Opnd.reg 7336] } } :=
  codeSlice_at shardCode_ok (i := 145) rfl

theorem code_3730 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3730]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3156, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 853] } } :=
  codeSlice_at shardCode_ok (i := 146) rfl

theorem code_3731 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3731]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3157, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 852] } } :=
  codeSlice_at shardCode_ok (i := 147) rfl

theorem code_3732 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3732]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7964],
          srcs := [PTX.Opnd.reg 3156, PTX.Opnd.reg 3157] } } :=
  codeSlice_at shardCode_ok (i := 148) rfl

theorem code_3733 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3733]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7965],
          srcs := [PTX.Opnd.reg 7964, PTX.Opnd.reg 7896, PTX.Opnd.reg 7337] } } :=
  codeSlice_at shardCode_ok (i := 149) rfl

theorem code_3734 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3734]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3158, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 851] } } :=
  codeSlice_at shardCode_ok (i := 150) rfl

theorem code_3735 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3735]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3159, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 850] } } :=
  codeSlice_at shardCode_ok (i := 151) rfl

theorem code_3736 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3736]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7966],
          srcs := [PTX.Opnd.reg 3158, PTX.Opnd.reg 3159] } } :=
  codeSlice_at shardCode_ok (i := 152) rfl

theorem code_3737 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3737]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7967],
          srcs := [PTX.Opnd.reg 7966, PTX.Opnd.reg 7896, PTX.Opnd.reg 7338] } } :=
  codeSlice_at shardCode_ok (i := 153) rfl

theorem code_3738 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3738]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3160, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 865] } } :=
  codeSlice_at shardCode_ok (i := 154) rfl

theorem code_3739 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3739]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3161, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 864] } } :=
  codeSlice_at shardCode_ok (i := 155) rfl

theorem code_3740 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3740]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7968],
          srcs := [PTX.Opnd.reg 3160, PTX.Opnd.reg 3161] } } :=
  codeSlice_at shardCode_ok (i := 156) rfl

theorem code_3741 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3741]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7969],
          srcs := [PTX.Opnd.reg 7968, PTX.Opnd.reg 7896, PTX.Opnd.reg 7339] } } :=
  codeSlice_at shardCode_ok (i := 157) rfl

theorem code_3742 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3742]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3162, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 863] } } :=
  codeSlice_at shardCode_ok (i := 158) rfl

theorem code_3743 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3743]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3163, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 862] } } :=
  codeSlice_at shardCode_ok (i := 159) rfl

theorem code_3744 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3744]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7970],
          srcs := [PTX.Opnd.reg 3162, PTX.Opnd.reg 3163] } } :=
  codeSlice_at shardCode_ok (i := 160) rfl

theorem code_3745 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3745]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7971],
          srcs := [PTX.Opnd.reg 7970, PTX.Opnd.reg 7896, PTX.Opnd.reg 7340] } } :=
  codeSlice_at shardCode_ok (i := 161) rfl

theorem code_3746 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3746]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3164, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 861] } } :=
  codeSlice_at shardCode_ok (i := 162) rfl

theorem code_3747 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3747]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3165, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 860] } } :=
  codeSlice_at shardCode_ok (i := 163) rfl

theorem code_3748 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3748]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7972],
          srcs := [PTX.Opnd.reg 3164, PTX.Opnd.reg 3165] } } :=
  codeSlice_at shardCode_ok (i := 164) rfl

theorem code_3749 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3749]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7973],
          srcs := [PTX.Opnd.reg 7972, PTX.Opnd.reg 7896, PTX.Opnd.reg 7341] } } :=
  codeSlice_at shardCode_ok (i := 165) rfl

theorem code_3750 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3750]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3166, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 859] } } :=
  codeSlice_at shardCode_ok (i := 166) rfl

theorem code_3751 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3751]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3167, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 858] } } :=
  codeSlice_at shardCode_ok (i := 167) rfl

theorem code_3752 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3752]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7974],
          srcs := [PTX.Opnd.reg 3166, PTX.Opnd.reg 3167] } } :=
  codeSlice_at shardCode_ok (i := 168) rfl

theorem code_3753 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3753]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7975],
          srcs := [PTX.Opnd.reg 7974, PTX.Opnd.reg 7896, PTX.Opnd.reg 7342] } } :=
  codeSlice_at shardCode_ok (i := 169) rfl

theorem code_3754 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3754]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3168, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 873] } } :=
  codeSlice_at shardCode_ok (i := 170) rfl

theorem code_3755 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3755]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3169, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 872] } } :=
  codeSlice_at shardCode_ok (i := 171) rfl

theorem code_3756 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3756]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7976],
          srcs := [PTX.Opnd.reg 3168, PTX.Opnd.reg 3169] } } :=
  codeSlice_at shardCode_ok (i := 172) rfl

theorem code_3757 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3757]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7977],
          srcs := [PTX.Opnd.reg 7976, PTX.Opnd.reg 7896, PTX.Opnd.reg 7343] } } :=
  codeSlice_at shardCode_ok (i := 173) rfl

theorem code_3758 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3758]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3170, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 871] } } :=
  codeSlice_at shardCode_ok (i := 174) rfl

theorem code_3759 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3759]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3171, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 870] } } :=
  codeSlice_at shardCode_ok (i := 175) rfl

theorem code_3760 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3760]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7978],
          srcs := [PTX.Opnd.reg 3170, PTX.Opnd.reg 3171] } } :=
  codeSlice_at shardCode_ok (i := 176) rfl

theorem code_3761 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3761]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7979],
          srcs := [PTX.Opnd.reg 7978, PTX.Opnd.reg 7896, PTX.Opnd.reg 7344] } } :=
  codeSlice_at shardCode_ok (i := 177) rfl

theorem code_3762 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3762]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3172, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 869] } } :=
  codeSlice_at shardCode_ok (i := 178) rfl

theorem code_3763 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3763]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3173, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 868] } } :=
  codeSlice_at shardCode_ok (i := 179) rfl

theorem code_3764 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3764]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7980],
          srcs := [PTX.Opnd.reg 3172, PTX.Opnd.reg 3173] } } :=
  codeSlice_at shardCode_ok (i := 180) rfl

theorem code_3765 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3765]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7981],
          srcs := [PTX.Opnd.reg 7980, PTX.Opnd.reg 7896, PTX.Opnd.reg 7345] } } :=
  codeSlice_at shardCode_ok (i := 181) rfl

theorem code_3766 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3766]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3174, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 867] } } :=
  codeSlice_at shardCode_ok (i := 182) rfl

theorem code_3767 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3767]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3175, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 866] } } :=
  codeSlice_at shardCode_ok (i := 183) rfl

theorem code_3768 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3768]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7982],
          srcs := [PTX.Opnd.reg 3174, PTX.Opnd.reg 3175] } } :=
  codeSlice_at shardCode_ok (i := 184) rfl

theorem code_3769 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3769]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7983],
          srcs := [PTX.Opnd.reg 7982, PTX.Opnd.reg 7896, PTX.Opnd.reg 7346] } } :=
  codeSlice_at shardCode_ok (i := 185) rfl

theorem code_3770 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3770]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3176, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 881] } } :=
  codeSlice_at shardCode_ok (i := 186) rfl

theorem code_3771 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3771]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3177, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 880] } } :=
  codeSlice_at shardCode_ok (i := 187) rfl

theorem code_3772 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3772]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7984],
          srcs := [PTX.Opnd.reg 3176, PTX.Opnd.reg 3177] } } :=
  codeSlice_at shardCode_ok (i := 188) rfl

theorem code_3773 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3773]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7985],
          srcs := [PTX.Opnd.reg 7984, PTX.Opnd.reg 7896, PTX.Opnd.reg 7347] } } :=
  codeSlice_at shardCode_ok (i := 189) rfl

theorem code_3774 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3774]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3178, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 879] } } :=
  codeSlice_at shardCode_ok (i := 190) rfl

theorem code_3775 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3775]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3179, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 878] } } :=
  codeSlice_at shardCode_ok (i := 191) rfl

theorem code_3776 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3776]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7986],
          srcs := [PTX.Opnd.reg 3178, PTX.Opnd.reg 3179] } } :=
  codeSlice_at shardCode_ok (i := 192) rfl

theorem code_3777 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3777]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7987],
          srcs := [PTX.Opnd.reg 7986, PTX.Opnd.reg 7896, PTX.Opnd.reg 7348] } } :=
  codeSlice_at shardCode_ok (i := 193) rfl

theorem code_3778 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3778]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3180, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 877] } } :=
  codeSlice_at shardCode_ok (i := 194) rfl

theorem code_3779 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3779]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3181, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 876] } } :=
  codeSlice_at shardCode_ok (i := 195) rfl

theorem code_3780 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3780]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7988],
          srcs := [PTX.Opnd.reg 3180, PTX.Opnd.reg 3181] } } :=
  codeSlice_at shardCode_ok (i := 196) rfl

theorem code_3781 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3781]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7989],
          srcs := [PTX.Opnd.reg 7988, PTX.Opnd.reg 7896, PTX.Opnd.reg 7349] } } :=
  codeSlice_at shardCode_ok (i := 197) rfl

theorem code_3782 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3782]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3182, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 875] } } :=
  codeSlice_at shardCode_ok (i := 198) rfl

theorem code_3783 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3783]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3183, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 874] } } :=
  codeSlice_at shardCode_ok (i := 199) rfl

theorem code_3784 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3784]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7990],
          srcs := [PTX.Opnd.reg 3182, PTX.Opnd.reg 3183] } } :=
  codeSlice_at shardCode_ok (i := 200) rfl

theorem code_3785 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3785]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7991],
          srcs := [PTX.Opnd.reg 7990, PTX.Opnd.reg 7896, PTX.Opnd.reg 7350] } } :=
  codeSlice_at shardCode_ok (i := 201) rfl

theorem code_3786 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3786]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3184, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 889] } } :=
  codeSlice_at shardCode_ok (i := 202) rfl

theorem code_3787 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3787]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3185, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 888] } } :=
  codeSlice_at shardCode_ok (i := 203) rfl

theorem code_3788 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3788]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7992],
          srcs := [PTX.Opnd.reg 3184, PTX.Opnd.reg 3185] } } :=
  codeSlice_at shardCode_ok (i := 204) rfl

theorem code_3789 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3789]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7993],
          srcs := [PTX.Opnd.reg 7992, PTX.Opnd.reg 7896, PTX.Opnd.reg 7351] } } :=
  codeSlice_at shardCode_ok (i := 205) rfl

theorem code_3790 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3790]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3186, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 887] } } :=
  codeSlice_at shardCode_ok (i := 206) rfl

theorem code_3791 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3791]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3187, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 886] } } :=
  codeSlice_at shardCode_ok (i := 207) rfl

theorem code_3792 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3792]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7994],
          srcs := [PTX.Opnd.reg 3186, PTX.Opnd.reg 3187] } } :=
  codeSlice_at shardCode_ok (i := 208) rfl

theorem code_3793 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3793]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7995],
          srcs := [PTX.Opnd.reg 7994, PTX.Opnd.reg 7896, PTX.Opnd.reg 7352] } } :=
  codeSlice_at shardCode_ok (i := 209) rfl

theorem code_3794 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3794]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3188, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 885] } } :=
  codeSlice_at shardCode_ok (i := 210) rfl

theorem code_3795 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3795]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3189, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 884] } } :=
  codeSlice_at shardCode_ok (i := 211) rfl

theorem code_3796 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3796]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7996],
          srcs := [PTX.Opnd.reg 3188, PTX.Opnd.reg 3189] } } :=
  codeSlice_at shardCode_ok (i := 212) rfl

theorem code_3797 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3797]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7997],
          srcs := [PTX.Opnd.reg 7996, PTX.Opnd.reg 7896, PTX.Opnd.reg 7353] } } :=
  codeSlice_at shardCode_ok (i := 213) rfl

theorem code_3798 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3798]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3190, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 883] } } :=
  codeSlice_at shardCode_ok (i := 214) rfl

theorem code_3799 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3799]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3191, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 882] } } :=
  codeSlice_at shardCode_ok (i := 215) rfl

theorem code_3800 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3800]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7998],
          srcs := [PTX.Opnd.reg 3190, PTX.Opnd.reg 3191] } } :=
  codeSlice_at shardCode_ok (i := 216) rfl

theorem code_3801 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3801]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7999],
          srcs := [PTX.Opnd.reg 7998, PTX.Opnd.reg 7896, PTX.Opnd.reg 7354] } } :=
  codeSlice_at shardCode_ok (i := 217) rfl

theorem code_3802 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3802]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3192, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 897] } } :=
  codeSlice_at shardCode_ok (i := 218) rfl

theorem code_3803 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3803]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3193, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 896] } } :=
  codeSlice_at shardCode_ok (i := 219) rfl

theorem code_3804 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3804]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8000],
          srcs := [PTX.Opnd.reg 3192, PTX.Opnd.reg 3193] } } :=
  codeSlice_at shardCode_ok (i := 220) rfl

theorem code_3805 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3805]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8001],
          srcs := [PTX.Opnd.reg 8000, PTX.Opnd.reg 7896, PTX.Opnd.reg 7355] } } :=
  codeSlice_at shardCode_ok (i := 221) rfl

theorem code_3806 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3806]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3194, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 895] } } :=
  codeSlice_at shardCode_ok (i := 222) rfl

theorem code_3807 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3807]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3195, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 894] } } :=
  codeSlice_at shardCode_ok (i := 223) rfl

theorem code_3808 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3808]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8002],
          srcs := [PTX.Opnd.reg 3194, PTX.Opnd.reg 3195] } } :=
  codeSlice_at shardCode_ok (i := 224) rfl

theorem code_3809 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3809]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8003],
          srcs := [PTX.Opnd.reg 8002, PTX.Opnd.reg 7896, PTX.Opnd.reg 7356] } } :=
  codeSlice_at shardCode_ok (i := 225) rfl

theorem code_3810 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3810]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3196, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 893] } } :=
  codeSlice_at shardCode_ok (i := 226) rfl

theorem code_3811 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3811]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3197, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 892] } } :=
  codeSlice_at shardCode_ok (i := 227) rfl

theorem code_3812 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3812]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8004],
          srcs := [PTX.Opnd.reg 3196, PTX.Opnd.reg 3197] } } :=
  codeSlice_at shardCode_ok (i := 228) rfl

theorem code_3813 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3813]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8005],
          srcs := [PTX.Opnd.reg 8004, PTX.Opnd.reg 7896, PTX.Opnd.reg 7357] } } :=
  codeSlice_at shardCode_ok (i := 229) rfl

theorem code_3814 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3814]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3198, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 891] } } :=
  codeSlice_at shardCode_ok (i := 230) rfl

theorem code_3815 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3815]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3199, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 890] } } :=
  codeSlice_at shardCode_ok (i := 231) rfl

theorem code_3816 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3816]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8006],
          srcs := [PTX.Opnd.reg 3198, PTX.Opnd.reg 3199] } } :=
  codeSlice_at shardCode_ok (i := 232) rfl

theorem code_3817 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3817]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8007],
          srcs := [PTX.Opnd.reg 8006, PTX.Opnd.reg 7896, PTX.Opnd.reg 7358] } } :=
  codeSlice_at shardCode_ok (i := 233) rfl

theorem code_3818 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3818]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3200, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 905] } } :=
  codeSlice_at shardCode_ok (i := 234) rfl

theorem code_3819 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3819]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3201, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 904] } } :=
  codeSlice_at shardCode_ok (i := 235) rfl

theorem code_3820 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3820]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8008],
          srcs := [PTX.Opnd.reg 3200, PTX.Opnd.reg 3201] } } :=
  codeSlice_at shardCode_ok (i := 236) rfl

theorem code_3821 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3821]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8009],
          srcs := [PTX.Opnd.reg 8008, PTX.Opnd.reg 7896, PTX.Opnd.reg 7359] } } :=
  codeSlice_at shardCode_ok (i := 237) rfl

theorem code_3822 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3822]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3202, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 903] } } :=
  codeSlice_at shardCode_ok (i := 238) rfl

theorem code_3823 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3823]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3203, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 902] } } :=
  codeSlice_at shardCode_ok (i := 239) rfl

theorem code_3824 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3824]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8010],
          srcs := [PTX.Opnd.reg 3202, PTX.Opnd.reg 3203] } } :=
  codeSlice_at shardCode_ok (i := 240) rfl

theorem code_3825 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3825]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8011],
          srcs := [PTX.Opnd.reg 8010, PTX.Opnd.reg 7896, PTX.Opnd.reg 7360] } } :=
  codeSlice_at shardCode_ok (i := 241) rfl

theorem code_3826 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3826]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3204, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 901] } } :=
  codeSlice_at shardCode_ok (i := 242) rfl

theorem code_3827 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3827]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3205, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 900] } } :=
  codeSlice_at shardCode_ok (i := 243) rfl

theorem code_3828 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3828]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8012],
          srcs := [PTX.Opnd.reg 3204, PTX.Opnd.reg 3205] } } :=
  codeSlice_at shardCode_ok (i := 244) rfl

theorem code_3829 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3829]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8013],
          srcs := [PTX.Opnd.reg 8012, PTX.Opnd.reg 7896, PTX.Opnd.reg 7361] } } :=
  codeSlice_at shardCode_ok (i := 245) rfl

theorem code_3830 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3830]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3206, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 899] } } :=
  codeSlice_at shardCode_ok (i := 246) rfl

theorem code_3831 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3831]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3207, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 898] } } :=
  codeSlice_at shardCode_ok (i := 247) rfl

theorem code_3832 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3832]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8014],
          srcs := [PTX.Opnd.reg 3206, PTX.Opnd.reg 3207] } } :=
  codeSlice_at shardCode_ok (i := 248) rfl

theorem code_3833 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3833]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8015],
          srcs := [PTX.Opnd.reg 8014, PTX.Opnd.reg 7896, PTX.Opnd.reg 7362] } } :=
  codeSlice_at shardCode_ok (i := 249) rfl

theorem code_3834 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3834]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3208, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 913] } } :=
  codeSlice_at shardCode_ok (i := 250) rfl

theorem code_3835 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3835]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3209, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 912] } } :=
  codeSlice_at shardCode_ok (i := 251) rfl

theorem code_3836 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3836]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8016],
          srcs := [PTX.Opnd.reg 3208, PTX.Opnd.reg 3209] } } :=
  codeSlice_at shardCode_ok (i := 252) rfl

theorem code_3837 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3837]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8017],
          srcs := [PTX.Opnd.reg 8016, PTX.Opnd.reg 7896, PTX.Opnd.reg 7363] } } :=
  codeSlice_at shardCode_ok (i := 253) rfl

theorem code_3838 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3838]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3210, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 911] } } :=
  codeSlice_at shardCode_ok (i := 254) rfl

theorem code_3839 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3839]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3211, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 910] } } :=
  codeSlice_at shardCode_ok (i := 255) rfl

theorem code_3840 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3840]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8018],
          srcs := [PTX.Opnd.reg 3210, PTX.Opnd.reg 3211] } } :=
  codeSlice_at shardCode_ok (i := 256) rfl

theorem code_3841 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3841]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8019],
          srcs := [PTX.Opnd.reg 8018, PTX.Opnd.reg 7896, PTX.Opnd.reg 7364] } } :=
  codeSlice_at shardCode_ok (i := 257) rfl

theorem code_3842 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3842]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3212, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 909] } } :=
  codeSlice_at shardCode_ok (i := 258) rfl

theorem code_3843 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3843]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3213, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 908] } } :=
  codeSlice_at shardCode_ok (i := 259) rfl

theorem code_3844 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3844]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8020],
          srcs := [PTX.Opnd.reg 3212, PTX.Opnd.reg 3213] } } :=
  codeSlice_at shardCode_ok (i := 260) rfl

theorem code_3845 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3845]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8021],
          srcs := [PTX.Opnd.reg 8020, PTX.Opnd.reg 7896, PTX.Opnd.reg 7365] } } :=
  codeSlice_at shardCode_ok (i := 261) rfl

theorem code_3846 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3846]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3214, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 907] } } :=
  codeSlice_at shardCode_ok (i := 262) rfl

theorem code_3847 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3847]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.bf16),
          rnd := none, ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 3215, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 906] } } :=
  codeSlice_at shardCode_ok (i := 263) rfl

theorem code_3848 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3848]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8022],
          srcs := [PTX.Opnd.reg 3214, PTX.Opnd.reg 3215] } } :=
  codeSlice_at shardCode_ok (i := 264) rfl

theorem code_3849 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3849]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8023],
          srcs := [PTX.Opnd.reg 8022, PTX.Opnd.reg 7896, PTX.Opnd.reg 7366] } } :=
  codeSlice_at shardCode_ok (i := 265) rfl

theorem code_3850 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3850]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 493], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 266) rfl

theorem code_3851 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3851]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 1047],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 493] } } :=
  codeSlice_at shardCode_ok (i := 267) rfl

theorem code_3852 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3852]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 16,
          sat := false, dsts := [some 3216], srcs := [PTX.Opnd.reg 1047, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 268) rfl

theorem code_3853 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3853]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3217], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 3216] } } :=
  codeSlice_at shardCode_ok (i := 269) rfl

theorem code_3854 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3854]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3218],
          srcs := [PTX.Opnd.imm 128, PTX.Opnd.imm 0, PTX.Opnd.reg 493] } } :=
  codeSlice_at shardCode_ok (i := 270) rfl

theorem code_3855 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3855]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 3219],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.tid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 271) rfl

theorem code_3856 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3856]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3220], srcs := [PTX.Opnd.reg 3219, PTX.Opnd.imm 16] } } :=
  codeSlice_at shardCode_ok (i := 272) rfl

theorem code_3857 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3857]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3221], srcs := [PTX.Opnd.reg 3220, PTX.Opnd.imm 6291456] } } :=
  codeSlice_at shardCode_ok (i := 273) rfl

theorem code_3858 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3858]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3222], srcs := [PTX.Opnd.reg 3218, PTX.Opnd.reg 3221] } } :=
  codeSlice_at shardCode_ok (i := 274) rfl

theorem code_3859 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3859]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3223], srcs := [PTX.Opnd.reg 3222, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 275) rfl

theorem code_3860 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3860]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3224], srcs := [PTX.Opnd.reg 3222, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 276) rfl

theorem code_3861 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3861]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3225], srcs := [PTX.Opnd.reg 3222, PTX.Opnd.imm 96] } } :=
  codeSlice_at shardCode_ok (i := 277) rfl

theorem code_3862 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3862]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3226], srcs := [PTX.Opnd.reg 3222, PTX.Opnd.imm 80] } } :=
  codeSlice_at shardCode_ok (i := 278) rfl

theorem code_3863 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3863]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.max false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3227], srcs := [PTX.Opnd.reg 1229, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 279) rfl

theorem code_3864 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3864]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3228], srcs := [PTX.Opnd.reg 3227, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 280) rfl

theorem code_3865 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3865]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3229], srcs := [PTX.Opnd.reg 1224, PTX.Opnd.reg 3228] } } :=
  codeSlice_at shardCode_ok (i := 281) rfl

theorem code_3866 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3866]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3230], srcs := [PTX.Opnd.reg 3219, PTX.Opnd.imm 127] } } :=
  codeSlice_at shardCode_ok (i := 282) rfl

theorem code_3867 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3867]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3231], srcs := [PTX.Opnd.reg 3230, PTX.Opnd.reg 2868] } } :=
  codeSlice_at shardCode_ok (i := 283) rfl

theorem code_3868 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3868]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3232], srcs := [PTX.Opnd.reg 3231, PTX.Opnd.reg 1223] } } :=
  codeSlice_at shardCode_ok (i := 284) rfl

theorem code_3869 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3869]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3233], srcs := [PTX.Opnd.reg 3232, PTX.Opnd.reg 3229] } } :=
  codeSlice_at shardCode_ok (i := 285) rfl

theorem code_3870 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3870]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3234], srcs := [PTX.Opnd.reg 3233, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 286) rfl

theorem code_3871 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3871]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.min false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3235], srcs := [PTX.Opnd.reg 3234, PTX.Opnd.reg 3229] } } :=
  codeSlice_at shardCode_ok (i := 287) rfl

theorem code_3872 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3872]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3236], srcs := [PTX.Opnd.imm 32, PTX.Opnd.reg 3235] } } :=
  codeSlice_at shardCode_ok (i := 288) rfl

theorem code_3873 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3873]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.max false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3081], srcs := [PTX.Opnd.reg 3236, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 289) rfl

theorem code_3874 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3874]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 3080],
          srcs := [PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 290) rfl

theorem code_3875 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3875]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 3079], srcs := [PTX.Opnd.reg 3080, PTX.Opnd.reg 3081] } } :=
  codeSlice_at shardCode_ok (i := 291) rfl

theorem code_3876 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3876]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3237], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 292) rfl

theorem code_3877 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3877]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 494], srcs := [PTX.Opnd.reg 3237, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 293) rfl

theorem code_3878 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3878]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3238, some 3239], srcs := [PTX.Opnd.reg 7897] } } :=
  codeSlice_at shardCode_ok (i := 294) rfl

theorem code_3879 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3879]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3240],
          srcs := [PTX.Opnd.reg 3238, PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 494] } } :=
  codeSlice_at shardCode_ok (i := 295) rfl

theorem code_3880 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3880]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3241], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 296) rfl

theorem code_3881 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3881]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 495], srcs := [PTX.Opnd.reg 3241, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 297) rfl

theorem code_3882 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3882]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3242],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3239, PTX.Opnd.reg 495] } } :=
  codeSlice_at shardCode_ok (i := 298) rfl

theorem code_3883 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3883]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3243], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 299) rfl

theorem code_3884 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3884]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 496], srcs := [PTX.Opnd.reg 3243, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 300) rfl

theorem code_3885 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3885]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3244, some 3245], srcs := [PTX.Opnd.reg 7899] } } :=
  codeSlice_at shardCode_ok (i := 301) rfl

theorem code_3886 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3886]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3246],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3244, PTX.Opnd.reg 496] } } :=
  codeSlice_at shardCode_ok (i := 302) rfl

theorem code_3887 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3887]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3247], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 303) rfl

theorem code_3888 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3888]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 497], srcs := [PTX.Opnd.reg 3247, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 304) rfl

theorem code_3889 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3889]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3248],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3245, PTX.Opnd.reg 497] } } :=
  codeSlice_at shardCode_ok (i := 305) rfl

theorem code_3890 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3890]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3249], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 16] } } :=
  codeSlice_at shardCode_ok (i := 306) rfl

theorem code_3891 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3891]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 498], srcs := [PTX.Opnd.reg 3249, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 307) rfl

theorem code_3892 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3892]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3250, some 3251], srcs := [PTX.Opnd.reg 7901] } } :=
  codeSlice_at shardCode_ok (i := 308) rfl

theorem code_3893 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3893]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3252],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3250, PTX.Opnd.reg 498] } } :=
  codeSlice_at shardCode_ok (i := 309) rfl

theorem code_3894 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3894]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3253], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 310) rfl

theorem code_3895 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3895]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 499], srcs := [PTX.Opnd.reg 3253, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 311) rfl

theorem code_3896 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3896]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3254],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3251, PTX.Opnd.reg 499] } } :=
  codeSlice_at shardCode_ok (i := 312) rfl

theorem code_3897 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3897]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3255], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 313) rfl

theorem code_3898 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3898]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 500], srcs := [PTX.Opnd.reg 3255, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 314) rfl

theorem code_3899 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3899]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3256, some 3257], srcs := [PTX.Opnd.reg 7903] } } :=
  codeSlice_at shardCode_ok (i := 315) rfl

theorem code_3900 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3900]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3258],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3256, PTX.Opnd.reg 500] } } :=
  codeSlice_at shardCode_ok (i := 316) rfl

theorem code_3901 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3901]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3259], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 317) rfl

theorem code_3902 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3902]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 501], srcs := [PTX.Opnd.reg 3259, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 318) rfl

theorem code_3903 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3903]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3260],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3257, PTX.Opnd.reg 501] } } :=
  codeSlice_at shardCode_ok (i := 319) rfl

theorem code_3904 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3904]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3261], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 256] } } :=
  codeSlice_at shardCode_ok (i := 320) rfl

theorem code_3905 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3905]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 502], srcs := [PTX.Opnd.reg 3261, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 321) rfl

theorem code_3906 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3906]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3262, some 3263], srcs := [PTX.Opnd.reg 7905] } } :=
  codeSlice_at shardCode_ok (i := 322) rfl

theorem code_3907 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3907]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3264],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3262, PTX.Opnd.reg 502] } } :=
  codeSlice_at shardCode_ok (i := 323) rfl

theorem code_3908 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3908]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3265], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 512] } } :=
  codeSlice_at shardCode_ok (i := 324) rfl

theorem code_3909 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3909]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 503], srcs := [PTX.Opnd.reg 3265, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 325) rfl

theorem code_3910 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3910]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3266],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3263, PTX.Opnd.reg 503] } } :=
  codeSlice_at shardCode_ok (i := 326) rfl

theorem code_3911 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3911]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3267], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 1024] } } :=
  codeSlice_at shardCode_ok (i := 327) rfl

theorem code_3912 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3912]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 504], srcs := [PTX.Opnd.reg 3267, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 328) rfl

theorem code_3913 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3913]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3268, some 3269], srcs := [PTX.Opnd.reg 7907] } } :=
  codeSlice_at shardCode_ok (i := 329) rfl

theorem code_3914 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3914]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3270],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3268, PTX.Opnd.reg 504] } } :=
  codeSlice_at shardCode_ok (i := 330) rfl

theorem code_3915 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3915]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3271], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 331) rfl

theorem code_3916 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3916]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 505], srcs := [PTX.Opnd.reg 3271, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 332) rfl

theorem code_3917 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3917]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3272],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3269, PTX.Opnd.reg 505] } } :=
  codeSlice_at shardCode_ok (i := 333) rfl

theorem code_3918 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3918]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3273], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 4096] } } :=
  codeSlice_at shardCode_ok (i := 334) rfl

theorem code_3919 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3919]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 506], srcs := [PTX.Opnd.reg 3273, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 335) rfl

theorem code_3920 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3920]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3274, some 3275], srcs := [PTX.Opnd.reg 7909] } } :=
  codeSlice_at shardCode_ok (i := 336) rfl

theorem code_3921 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3921]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3276],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3274, PTX.Opnd.reg 506] } } :=
  codeSlice_at shardCode_ok (i := 337) rfl

theorem code_3922 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3922]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3277], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 8192] } } :=
  codeSlice_at shardCode_ok (i := 338) rfl

theorem code_3923 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3923]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 507], srcs := [PTX.Opnd.reg 3277, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 339) rfl

theorem code_3924 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3924]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3278],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3275, PTX.Opnd.reg 507] } } :=
  codeSlice_at shardCode_ok (i := 340) rfl

theorem code_3925 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3925]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3279], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 16384] } } :=
  codeSlice_at shardCode_ok (i := 341) rfl

theorem code_3926 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3926]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 508], srcs := [PTX.Opnd.reg 3279, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 342) rfl

theorem code_3927 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3927]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3280, some 3281], srcs := [PTX.Opnd.reg 7911] } } :=
  codeSlice_at shardCode_ok (i := 343) rfl

theorem code_3928 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3928]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3282],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3280, PTX.Opnd.reg 508] } } :=
  codeSlice_at shardCode_ok (i := 344) rfl

theorem code_3929 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3929]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3283], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 32768] } } :=
  codeSlice_at shardCode_ok (i := 345) rfl

theorem code_3930 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3930]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 509], srcs := [PTX.Opnd.reg 3283, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 346) rfl

theorem code_3931 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3931]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3284],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3281, PTX.Opnd.reg 509] } } :=
  codeSlice_at shardCode_ok (i := 347) rfl

theorem code_3932 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3932]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3285], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 65536] } } :=
  codeSlice_at shardCode_ok (i := 348) rfl

theorem code_3933 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3933]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 510], srcs := [PTX.Opnd.reg 3285, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 349) rfl

theorem code_3934 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3934]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3286, some 3287], srcs := [PTX.Opnd.reg 7913] } } :=
  codeSlice_at shardCode_ok (i := 350) rfl

theorem code_3935 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3935]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3288],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3286, PTX.Opnd.reg 510] } } :=
  codeSlice_at shardCode_ok (i := 351) rfl

theorem code_3936 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3936]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3289], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 131072] } } :=
  codeSlice_at shardCode_ok (i := 352) rfl

theorem code_3937 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3937]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 511], srcs := [PTX.Opnd.reg 3289, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 353) rfl

theorem code_3938 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3938]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3290],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3287, PTX.Opnd.reg 511] } } :=
  codeSlice_at shardCode_ok (i := 354) rfl

theorem code_3939 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3939]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3291], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 262144] } } :=
  codeSlice_at shardCode_ok (i := 355) rfl

theorem code_3940 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3940]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 512], srcs := [PTX.Opnd.reg 3291, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 356) rfl

theorem code_3941 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3941]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3292, some 3293], srcs := [PTX.Opnd.reg 7915] } } :=
  codeSlice_at shardCode_ok (i := 357) rfl

theorem code_3942 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3942]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3294],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3292, PTX.Opnd.reg 512] } } :=
  codeSlice_at shardCode_ok (i := 358) rfl

theorem code_3943 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3943]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3295], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 524288] } } :=
  codeSlice_at shardCode_ok (i := 359) rfl

theorem code_3944 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3944]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 513], srcs := [PTX.Opnd.reg 3295, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 360) rfl

theorem code_3945 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3945]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3296],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3293, PTX.Opnd.reg 513] } } :=
  codeSlice_at shardCode_ok (i := 361) rfl

theorem code_3946 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3946]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3297], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 1048576] } } :=
  codeSlice_at shardCode_ok (i := 362) rfl

theorem code_3947 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3947]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 514], srcs := [PTX.Opnd.reg 3297, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 363) rfl

theorem code_3948 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3948]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3298, some 3299], srcs := [PTX.Opnd.reg 7917] } } :=
  codeSlice_at shardCode_ok (i := 364) rfl

theorem code_3949 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3949]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3300],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3298, PTX.Opnd.reg 514] } } :=
  codeSlice_at shardCode_ok (i := 365) rfl

theorem code_3950 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3950]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3301], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 2097152] } } :=
  codeSlice_at shardCode_ok (i := 366) rfl

theorem code_3951 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3951]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 515], srcs := [PTX.Opnd.reg 3301, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 367) rfl

theorem code_3952 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3952]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3302],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3299, PTX.Opnd.reg 515] } } :=
  codeSlice_at shardCode_ok (i := 368) rfl

theorem code_3953 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3953]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3303], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 4194304] } } :=
  codeSlice_at shardCode_ok (i := 369) rfl

theorem code_3954 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3954]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 516], srcs := [PTX.Opnd.reg 3303, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 370) rfl

theorem code_3955 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3955]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3304, some 3305], srcs := [PTX.Opnd.reg 7919] } } :=
  codeSlice_at shardCode_ok (i := 371) rfl

theorem code_3956 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3956]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3306],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3304, PTX.Opnd.reg 516] } } :=
  codeSlice_at shardCode_ok (i := 372) rfl

theorem code_3957 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3957]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3307], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 8388608] } } :=
  codeSlice_at shardCode_ok (i := 373) rfl

theorem code_3958 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3958]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 517], srcs := [PTX.Opnd.reg 3307, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 374) rfl

theorem code_3959 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3959]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3308],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3305, PTX.Opnd.reg 517] } } :=
  codeSlice_at shardCode_ok (i := 375) rfl

theorem code_3960 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3960]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3309], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 16777216] } } :=
  codeSlice_at shardCode_ok (i := 376) rfl

theorem code_3961 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3961]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 518], srcs := [PTX.Opnd.reg 3309, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 377) rfl

theorem code_3962 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3962]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3310, some 3311], srcs := [PTX.Opnd.reg 7921] } } :=
  codeSlice_at shardCode_ok (i := 378) rfl

theorem code_3963 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3963]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3312],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3310, PTX.Opnd.reg 518] } } :=
  codeSlice_at shardCode_ok (i := 379) rfl

theorem code_3964 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3964]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3313], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 33554432] } } :=
  codeSlice_at shardCode_ok (i := 380) rfl

theorem code_3965 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3965]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 519], srcs := [PTX.Opnd.reg 3313, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 381) rfl

theorem code_3966 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3966]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3314],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3311, PTX.Opnd.reg 519] } } :=
  codeSlice_at shardCode_ok (i := 382) rfl

theorem code_3967 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3967]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3315], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 67108864] } } :=
  codeSlice_at shardCode_ok (i := 383) rfl

theorem code_3968 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3968]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 520], srcs := [PTX.Opnd.reg 3315, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 384) rfl

theorem code_3969 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3969]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3316, some 3317], srcs := [PTX.Opnd.reg 7923] } } :=
  codeSlice_at shardCode_ok (i := 385) rfl

theorem code_3970 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3970]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3318],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3316, PTX.Opnd.reg 520] } } :=
  codeSlice_at shardCode_ok (i := 386) rfl

theorem code_3971 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3971]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3319], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 134217728] } } :=
  codeSlice_at shardCode_ok (i := 387) rfl

theorem code_3972 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3972]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 521], srcs := [PTX.Opnd.reg 3319, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 388) rfl

theorem code_3973 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3973]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3320],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3317, PTX.Opnd.reg 521] } } :=
  codeSlice_at shardCode_ok (i := 389) rfl

theorem code_3974 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3974]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3321], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 268435456] } } :=
  codeSlice_at shardCode_ok (i := 390) rfl

theorem code_3975 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3975]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 522], srcs := [PTX.Opnd.reg 3321, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 391) rfl

theorem code_3976 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3976]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3322, some 3323], srcs := [PTX.Opnd.reg 7925] } } :=
  codeSlice_at shardCode_ok (i := 392) rfl

theorem code_3977 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3977]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3324],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3322, PTX.Opnd.reg 522] } } :=
  codeSlice_at shardCode_ok (i := 393) rfl

theorem code_3978 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3978]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3325], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 536870912] } } :=
  codeSlice_at shardCode_ok (i := 394) rfl

theorem code_3979 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3979]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 523], srcs := [PTX.Opnd.reg 3325, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 395) rfl

theorem code_3980 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3980]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3326],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3323, PTX.Opnd.reg 523] } } :=
  codeSlice_at shardCode_ok (i := 396) rfl

theorem code_3981 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3981]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3327], srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm 1073741824] } } :=
  codeSlice_at shardCode_ok (i := 397) rfl

theorem code_3982 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3982]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 524], srcs := [PTX.Opnd.reg 3327, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 398) rfl

theorem code_3983 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3983]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3328, some 3329], srcs := [PTX.Opnd.reg 7927] } } :=
  codeSlice_at shardCode_ok (i := 399) rfl

theorem code_3984 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3984]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3330],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3328, PTX.Opnd.reg 524] } } :=
  codeSlice_at shardCode_ok (i := 400) (by kernel_rfl)

theorem code_3985 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3985]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 525],
          srcs := [PTX.Opnd.reg 3079, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 401) (by kernel_rfl)

theorem code_3986 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3986]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3331],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3329, PTX.Opnd.reg 525] } } :=
  codeSlice_at shardCode_ok (i := 402) (by kernel_rfl)

theorem code_3987 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3987]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3332], srcs := [PTX.Opnd.imm 64, PTX.Opnd.reg 3235] } } :=
  codeSlice_at shardCode_ok (i := 403) (by kernel_rfl)

theorem code_3988 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3988]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.max false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 3083], srcs := [PTX.Opnd.reg 3332, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 404) (by kernel_rfl)

theorem code_3989 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3989]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 3082], srcs := [PTX.Opnd.reg 3080, PTX.Opnd.reg 3083] } } :=
  codeSlice_at shardCode_ok (i := 405) (by kernel_rfl)

theorem code_3990 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3990]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3333], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 406) (by kernel_rfl)

theorem code_3991 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3991]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 526], srcs := [PTX.Opnd.reg 3333, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 407) (by kernel_rfl)

theorem code_3992 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3992]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3334, some 3335], srcs := [PTX.Opnd.reg 7929] } } :=
  codeSlice_at shardCode_ok (i := 408) (by kernel_rfl)

theorem code_3993 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3993]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3336],
          srcs := [PTX.Opnd.reg 3334, PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 526] } } :=
  codeSlice_at shardCode_ok (i := 409) (by kernel_rfl)

theorem code_3994 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3994]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3337], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 410) (by kernel_rfl)

theorem code_3995 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3995]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 527], srcs := [PTX.Opnd.reg 3337, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 411) (by kernel_rfl)

theorem code_3996 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3996]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3338],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3335, PTX.Opnd.reg 527] } } :=
  codeSlice_at shardCode_ok (i := 412) (by kernel_rfl)

theorem code_3997 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3997]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3339], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 413) (by kernel_rfl)

theorem code_3998 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3998]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 528], srcs := [PTX.Opnd.reg 3339, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 414) (by kernel_rfl)

theorem code_3999 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3999]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3340, some 3341], srcs := [PTX.Opnd.reg 7931] } } :=
  codeSlice_at shardCode_ok (i := 415) (by kernel_rfl)

theorem code_4000 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4000]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3342],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3340, PTX.Opnd.reg 528] } } :=
  codeSlice_at shardCode_ok (i := 416) (by kernel_rfl)

theorem code_4001 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4001]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3343], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 417) (by kernel_rfl)

theorem code_4002 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4002]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 529], srcs := [PTX.Opnd.reg 3343, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 418) (by kernel_rfl)

theorem code_4003 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4003]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3344],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3341, PTX.Opnd.reg 529] } } :=
  codeSlice_at shardCode_ok (i := 419) (by kernel_rfl)

theorem code_4004 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4004]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3345], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 16] } } :=
  codeSlice_at shardCode_ok (i := 420) (by kernel_rfl)

theorem code_4005 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4005]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 530], srcs := [PTX.Opnd.reg 3345, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 421) (by kernel_rfl)

theorem code_4006 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4006]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3346, some 3347], srcs := [PTX.Opnd.reg 7933] } } :=
  codeSlice_at shardCode_ok (i := 422) (by kernel_rfl)

theorem code_4007 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4007]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3348],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3346, PTX.Opnd.reg 530] } } :=
  codeSlice_at shardCode_ok (i := 423) (by kernel_rfl)

theorem code_4008 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4008]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3349], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 424) (by kernel_rfl)

theorem code_4009 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4009]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 531], srcs := [PTX.Opnd.reg 3349, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 425) (by kernel_rfl)

theorem code_4010 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4010]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3350],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3347, PTX.Opnd.reg 531] } } :=
  codeSlice_at shardCode_ok (i := 426) (by kernel_rfl)

theorem code_4011 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4011]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3351], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 427) (by kernel_rfl)

theorem code_4012 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4012]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 532], srcs := [PTX.Opnd.reg 3351, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 428) (by kernel_rfl)

theorem code_4013 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4013]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3352, some 3353], srcs := [PTX.Opnd.reg 7935] } } :=
  codeSlice_at shardCode_ok (i := 429) (by kernel_rfl)

theorem code_4014 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4014]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3354],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3352, PTX.Opnd.reg 532] } } :=
  codeSlice_at shardCode_ok (i := 430) (by kernel_rfl)

theorem code_4015 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4015]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3355], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 431) (by kernel_rfl)

theorem code_4016 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4016]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 533], srcs := [PTX.Opnd.reg 3355, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 432) (by kernel_rfl)

theorem code_4017 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4017]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3356],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3353, PTX.Opnd.reg 533] } } :=
  codeSlice_at shardCode_ok (i := 433) (by kernel_rfl)

theorem code_4018 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4018]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3357], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 256] } } :=
  codeSlice_at shardCode_ok (i := 434) (by kernel_rfl)

theorem code_4019 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4019]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 534], srcs := [PTX.Opnd.reg 3357, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 435) (by kernel_rfl)

theorem code_4020 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4020]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3358, some 3359], srcs := [PTX.Opnd.reg 7937] } } :=
  codeSlice_at shardCode_ok (i := 436) (by kernel_rfl)

theorem code_4021 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4021]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3360],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3358, PTX.Opnd.reg 534] } } :=
  codeSlice_at shardCode_ok (i := 437) (by kernel_rfl)

theorem code_4022 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4022]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3361], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 512] } } :=
  codeSlice_at shardCode_ok (i := 438) (by kernel_rfl)

theorem code_4023 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4023]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 535], srcs := [PTX.Opnd.reg 3361, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 439) (by kernel_rfl)

theorem code_4024 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4024]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3362],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3359, PTX.Opnd.reg 535] } } :=
  codeSlice_at shardCode_ok (i := 440) (by kernel_rfl)

theorem code_4025 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4025]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3363], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 1024] } } :=
  codeSlice_at shardCode_ok (i := 441) (by kernel_rfl)

theorem code_4026 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4026]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 536], srcs := [PTX.Opnd.reg 3363, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 442) (by kernel_rfl)

theorem code_4027 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4027]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3364, some 3365], srcs := [PTX.Opnd.reg 7939] } } :=
  codeSlice_at shardCode_ok (i := 443) (by kernel_rfl)

theorem code_4028 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4028]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3366],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3364, PTX.Opnd.reg 536] } } :=
  codeSlice_at shardCode_ok (i := 444) (by kernel_rfl)

theorem code_4029 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4029]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3367], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 445) (by kernel_rfl)

theorem code_4030 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4030]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 537], srcs := [PTX.Opnd.reg 3367, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 446) (by kernel_rfl)

theorem code_4031 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4031]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3368],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3365, PTX.Opnd.reg 537] } } :=
  codeSlice_at shardCode_ok (i := 447) (by kernel_rfl)

theorem code_4032 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4032]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3369], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 4096] } } :=
  codeSlice_at shardCode_ok (i := 448) (by kernel_rfl)

theorem code_4033 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4033]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 538], srcs := [PTX.Opnd.reg 3369, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 449) (by kernel_rfl)

theorem code_4034 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4034]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3370, some 3371], srcs := [PTX.Opnd.reg 7941] } } :=
  codeSlice_at shardCode_ok (i := 450) (by kernel_rfl)

theorem code_4035 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4035]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3372],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3370, PTX.Opnd.reg 538] } } :=
  codeSlice_at shardCode_ok (i := 451) (by kernel_rfl)

theorem code_4036 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4036]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3373], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 8192] } } :=
  codeSlice_at shardCode_ok (i := 452) (by kernel_rfl)

theorem code_4037 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4037]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 539], srcs := [PTX.Opnd.reg 3373, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 453) (by kernel_rfl)

theorem code_4038 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4038]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3374],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3371, PTX.Opnd.reg 539] } } :=
  codeSlice_at shardCode_ok (i := 454) (by kernel_rfl)

theorem code_4039 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4039]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3375], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 16384] } } :=
  codeSlice_at shardCode_ok (i := 455) (by kernel_rfl)

theorem code_4040 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4040]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 540], srcs := [PTX.Opnd.reg 3375, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 456) (by kernel_rfl)

theorem code_4041 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4041]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3376, some 3377], srcs := [PTX.Opnd.reg 7943] } } :=
  codeSlice_at shardCode_ok (i := 457) (by kernel_rfl)

theorem code_4042 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4042]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3378],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3376, PTX.Opnd.reg 540] } } :=
  codeSlice_at shardCode_ok (i := 458) (by kernel_rfl)

theorem code_4043 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4043]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3379], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 32768] } } :=
  codeSlice_at shardCode_ok (i := 459) (by kernel_rfl)

theorem code_4044 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4044]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 541], srcs := [PTX.Opnd.reg 3379, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 460) (by kernel_rfl)

theorem code_4045 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4045]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3380],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3377, PTX.Opnd.reg 541] } } :=
  codeSlice_at shardCode_ok (i := 461) (by kernel_rfl)

theorem code_4046 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4046]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3381], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 65536] } } :=
  codeSlice_at shardCode_ok (i := 462) (by kernel_rfl)

theorem code_4047 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4047]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 542], srcs := [PTX.Opnd.reg 3381, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 463) (by kernel_rfl)

theorem code_4048 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4048]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3382, some 3383], srcs := [PTX.Opnd.reg 7945] } } :=
  codeSlice_at shardCode_ok (i := 464) (by kernel_rfl)

theorem code_4049 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4049]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3384],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3382, PTX.Opnd.reg 542] } } :=
  codeSlice_at shardCode_ok (i := 465) (by kernel_rfl)

theorem code_4050 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4050]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3385], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 131072] } } :=
  codeSlice_at shardCode_ok (i := 466) (by kernel_rfl)

theorem code_4051 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4051]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 543], srcs := [PTX.Opnd.reg 3385, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 467) (by kernel_rfl)

theorem code_4052 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4052]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3386],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3383, PTX.Opnd.reg 543] } } :=
  codeSlice_at shardCode_ok (i := 468) (by kernel_rfl)

theorem code_4053 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4053]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3387], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 262144] } } :=
  codeSlice_at shardCode_ok (i := 469) (by kernel_rfl)

theorem code_4054 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4054]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 544], srcs := [PTX.Opnd.reg 3387, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 470) (by kernel_rfl)

theorem code_4055 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4055]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3388, some 3389], srcs := [PTX.Opnd.reg 7947] } } :=
  codeSlice_at shardCode_ok (i := 471) (by kernel_rfl)

theorem code_4056 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4056]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3390],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3388, PTX.Opnd.reg 544] } } :=
  codeSlice_at shardCode_ok (i := 472) (by kernel_rfl)

theorem code_4057 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4057]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3391], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 524288] } } :=
  codeSlice_at shardCode_ok (i := 473) (by kernel_rfl)

theorem code_4058 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4058]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 545], srcs := [PTX.Opnd.reg 3391, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 474) (by kernel_rfl)

theorem code_4059 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4059]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3392],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3389, PTX.Opnd.reg 545] } } :=
  codeSlice_at shardCode_ok (i := 475) (by kernel_rfl)

theorem code_4060 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4060]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3393], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 1048576] } } :=
  codeSlice_at shardCode_ok (i := 476) (by kernel_rfl)

theorem code_4061 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4061]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 546], srcs := [PTX.Opnd.reg 3393, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 477) (by kernel_rfl)

theorem code_4062 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4062]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3394, some 3395], srcs := [PTX.Opnd.reg 7949] } } :=
  codeSlice_at shardCode_ok (i := 478) (by kernel_rfl)

theorem code_4063 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4063]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3396],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3394, PTX.Opnd.reg 546] } } :=
  codeSlice_at shardCode_ok (i := 479) (by kernel_rfl)

theorem code_4064 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4064]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3397], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 2097152] } } :=
  codeSlice_at shardCode_ok (i := 480) (by kernel_rfl)

theorem code_4065 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4065]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 547], srcs := [PTX.Opnd.reg 3397, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 481) (by kernel_rfl)

theorem code_4066 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4066]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3398],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3395, PTX.Opnd.reg 547] } } :=
  codeSlice_at shardCode_ok (i := 482) (by kernel_rfl)

theorem code_4067 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4067]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3399], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 4194304] } } :=
  codeSlice_at shardCode_ok (i := 483) (by kernel_rfl)

theorem code_4068 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4068]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 548], srcs := [PTX.Opnd.reg 3399, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 484) (by kernel_rfl)

theorem code_4069 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4069]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3400, some 3401], srcs := [PTX.Opnd.reg 7951] } } :=
  codeSlice_at shardCode_ok (i := 485) (by kernel_rfl)

theorem code_4070 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4070]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3402],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3400, PTX.Opnd.reg 548] } } :=
  codeSlice_at shardCode_ok (i := 486) (by kernel_rfl)

theorem code_4071 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4071]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3403], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 8388608] } } :=
  codeSlice_at shardCode_ok (i := 487) (by kernel_rfl)

theorem code_4072 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4072]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 549], srcs := [PTX.Opnd.reg 3403, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 488) (by kernel_rfl)

theorem code_4073 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4073]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3404],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3401, PTX.Opnd.reg 549] } } :=
  codeSlice_at shardCode_ok (i := 489) (by kernel_rfl)

theorem code_4074 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4074]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3405], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 16777216] } } :=
  codeSlice_at shardCode_ok (i := 490) (by kernel_rfl)

theorem code_4075 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4075]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 550], srcs := [PTX.Opnd.reg 3405, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 491) (by kernel_rfl)

theorem code_4076 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4076]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3406, some 3407], srcs := [PTX.Opnd.reg 7953] } } :=
  codeSlice_at shardCode_ok (i := 492) (by kernel_rfl)

theorem code_4077 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4077]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3408],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3406, PTX.Opnd.reg 550] } } :=
  codeSlice_at shardCode_ok (i := 493) (by kernel_rfl)

theorem code_4078 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4078]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3409], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 33554432] } } :=
  codeSlice_at shardCode_ok (i := 494) (by kernel_rfl)

theorem code_4079 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4079]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 551], srcs := [PTX.Opnd.reg 3409, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 495) (by kernel_rfl)

theorem code_4080 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4080]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3410],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3407, PTX.Opnd.reg 551] } } :=
  codeSlice_at shardCode_ok (i := 496) (by kernel_rfl)

theorem code_4081 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4081]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3411], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 67108864] } } :=
  codeSlice_at shardCode_ok (i := 497) (by kernel_rfl)

theorem code_4082 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4082]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 552], srcs := [PTX.Opnd.reg 3411, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 498) (by kernel_rfl)

theorem code_4083 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4083]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3412, some 3413], srcs := [PTX.Opnd.reg 7955] } } :=
  codeSlice_at shardCode_ok (i := 499) (by kernel_rfl)

theorem code_4084 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4084]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3414],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3412, PTX.Opnd.reg 552] } } :=
  codeSlice_at shardCode_ok (i := 500) (by kernel_rfl)

theorem code_4085 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4085]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3415], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 134217728] } } :=
  codeSlice_at shardCode_ok (i := 501) (by kernel_rfl)

theorem code_4086 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4086]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 553], srcs := [PTX.Opnd.reg 3415, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 502) (by kernel_rfl)

theorem code_4087 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4087]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3416],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3413, PTX.Opnd.reg 553] } } :=
  codeSlice_at shardCode_ok (i := 503) (by kernel_rfl)

theorem code_4088 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4088]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3417], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 268435456] } } :=
  codeSlice_at shardCode_ok (i := 504) (by kernel_rfl)

theorem code_4089 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4089]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 554], srcs := [PTX.Opnd.reg 3417, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 505) (by kernel_rfl)

theorem code_4090 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4090]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 3418, some 3419], srcs := [PTX.Opnd.reg 7957] } } :=
  codeSlice_at shardCode_ok (i := 506) (by kernel_rfl)

theorem code_4091 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4091]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3420],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3418, PTX.Opnd.reg 554] } } :=
  codeSlice_at shardCode_ok (i := 507) (by kernel_rfl)

theorem code_4092 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4092]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3421], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 536870912] } } :=
  codeSlice_at shardCode_ok (i := 508) (by kernel_rfl)

theorem code_4093 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4093]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 555], srcs := [PTX.Opnd.reg 3421, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 509) (by kernel_rfl)

theorem code_4094 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4094]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 3422],
          srcs := [PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 3419, PTX.Opnd.reg 555] } } :=
  codeSlice_at shardCode_ok (i := 510) (by kernel_rfl)

theorem code_4095 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[4095]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 3423], srcs := [PTX.Opnd.reg 3082, PTX.Opnd.imm 1073741824] } } :=
  codeSlice_at shardCode_ok (i := 511) (by kernel_rfl)

end PTX.Kernels.TmlFa4Fwd.Flow

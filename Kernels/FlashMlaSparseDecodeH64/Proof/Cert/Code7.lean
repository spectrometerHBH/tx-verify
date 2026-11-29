-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashMlaSparseDecodeH64.Proof.Cert.Shard7

@[expose] public section

set_option linter.style.longLine false

namespace PTX.Kernels.FlashMlaSparseDecodeH64.Flow
open PTX PTX.V5.Cert PTX.Kernels.FlashMlaSparseDecodeH64.Proof.Shard7

theorem code_3584 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3584]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.packed (PTX.DType.float (PTX.FType.e4m3)) 2, rnd := some (PTX.CvtRnd.rn),
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 2777, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 348] } }) :=
  codeSlice_at shardCode_ok (i := 0) rfl

theorem code_3585 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3585]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.bf16, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2776], srcs := [PTX.Opnd.reg 2777, PTX.Opnd.reg 2775] } }) :=
  codeSlice_at shardCode_ok (i := 1) rfl

theorem code_3586 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3586]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.packed (PTX.DType.float (PTX.FType.e4m3)) 2, rnd := some (PTX.CvtRnd.rn),
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 2779, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 349] } }) :=
  codeSlice_at shardCode_ok (i := 2) rfl

theorem code_3587 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3587]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.bf16, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2778], srcs := [PTX.Opnd.reg 2779, PTX.Opnd.reg 2775] } }) :=
  codeSlice_at shardCode_ok (i := 3) rfl

theorem code_3588 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3588]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.packed (PTX.DType.float (PTX.FType.e4m3)) 2, rnd := some (PTX.CvtRnd.rn),
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 2781, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 350] } }) :=
  codeSlice_at shardCode_ok (i := 4) rfl

theorem code_3589 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3589]? = some (
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.bf16, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 2780], srcs := [PTX.Opnd.reg 2781, PTX.Opnd.reg 2775] } }) :=
  codeSlice_at shardCode_ok (i := 5) rfl

theorem code_3590 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3590]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4027],
          srcs := [PTX.Opnd.reg 2778, PTX.Opnd.reg 2780] } }) :=
  codeSlice_at shardCode_ok (i := 6) rfl

theorem code_3591 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3591]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 4028],
          srcs := [PTX.Opnd.reg 2773, PTX.Opnd.reg 2776] } }) :=
  codeSlice_at shardCode_ok (i := 7) rfl

theorem code_3592 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3592]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2782], srcs := [PTX.Opnd.reg 2472, PTX.Opnd.imm 63488] } }) :=
  codeSlice_at shardCode_ok (i := 8) rfl

theorem code_3593 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3593]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 128, dsts := [some 4070],
          srcs := [PTX.Opnd.reg 4028, PTX.Opnd.reg 4027] } }) :=
  codeSlice_at shardCode_ok (i := 9) rfl

theorem code_3594 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3594]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 128, vec := 1,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2782 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 4070], mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 10) rfl

theorem code_3595 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3595]? = some (
    { guard := none,
      op := PTX.Op.fence (PTX.FenceInstr.proxy
          (PTX.ProxyFence.async (some (PTX.StateSpace.shared (PTX.SharedWindow.cta)))) none
          none) }) :=
  codeSlice_at shardCode_ok (i := 11) rfl

theorem code_3596 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3596]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2783], srcs := [PTX.Opnd.reg 2788, PTX.Opnd.imm 222792] } }) :=
  codeSlice_at shardCode_ok (i := 12) rfl

theorem code_3597 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3597]? = some (
    { guard := none,
      op := PTX.Op.mbarArrive 2783 0 (PTX.Opnd.imm 0) (PTX.Opnd.imm 1) false true
        (PTX.MbarScope.cta) none }) :=
  codeSlice_at shardCode_ok (i := 13) rfl

theorem code_3598 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3598]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2784], srcs := [PTX.Opnd.reg 2788, PTX.Opnd.imm 222824] } }) :=
  codeSlice_at shardCode_ok (i := 14) rfl

theorem code_3599 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3599]? = some (
    { guard := none,
      op := PTX.Op.mbarArrive 2784 0 (PTX.Opnd.imm 0) (PTX.Opnd.imm 1) false true
        (PTX.MbarScope.cta) none }) :=
  codeSlice_at shardCode_ok (i := 15) rfl

theorem code_3600 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3600]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 16, src := PTX.DType.int (PTX.IType.u) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 449, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 2988] } }) :=
  codeSlice_at shardCode_ok (i := 16) rfl

theorem code_3601 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3601]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 450], srcs := [PTX.Opnd.reg 449, PTX.Opnd.imm 255] } }) :=
  codeSlice_at shardCode_ok (i := 17) rfl

theorem code_3602 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3602]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 16,
          sat := false, dsts := [some 136], srcs := [PTX.Opnd.reg 351, PTX.Opnd.reg 450] } }) :=
  codeSlice_at shardCode_ok (i := 18) rfl

theorem code_3603 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3603]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 457], srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 136] } }) :=
  codeSlice_at shardCode_ok (i := 19) rfl

theorem code_3604 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3604]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2988], srcs := [PTX.Opnd.reg 2789, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 20) rfl

theorem code_3605 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3605]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2987], srcs := [PTX.Opnd.reg 2987, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 21) rfl

theorem code_3606 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3606]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 137], srcs := [PTX.Opnd.reg 2987, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 22) rfl

theorem code_3607 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3607]? = some (
    { guard := some (137, false), op := PTX.Op.bra 2667 false }) :=
  codeSlice_at shardCode_ok (i := 23) rfl

theorem code_3608 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3608]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2878],
          srcs := [PTX.Opnd.imm 12] } }) :=
  codeSlice_at shardCode_ok (i := 24) rfl

theorem code_3609 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3609]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2879],
          srcs := [PTX.Opnd.imm 384] } }) :=
  codeSlice_at shardCode_ok (i := 25) rfl

theorem code_3610 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3610]? = some (
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.reg 2878) (PTX.Opnd.reg 2879) false }) :=
  codeSlice_at shardCode_ok (i := 26) rfl

theorem code_3611 : PTX.Kernels.FlashMlaSparseDecodeH64.Decoded.kernel.code[3611]? = some (
    { guard := none, op := PTX.Op.ret }) :=
  codeSlice_at shardCode_ok (i := 27) rfl

end PTX.Kernels.FlashMlaSparseDecodeH64.Flow

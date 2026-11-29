-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.InklingRelDecode.Proof.Cert.Shard0

@[expose] public section

set_option linter.style.longLine false

namespace PTX.Kernels.InklingRelDecode.Flow
open PTX PTX.V5.Cert PTX.Kernels.InklingRelDecode.Proof.Shard0

theorem code_0 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[0]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.param "_rel_verify_kernel_param_24" false, off := 0 },
          dsts := [some 532], srcs := [], mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 0) rfl

theorem code_1 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[1]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.param "_rel_verify_kernel_param_23" false, off := 0 },
          dsts := [some 531], srcs := [], mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 1) rfl

theorem code_2 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[2]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.param "_rel_verify_kernel_param_22" false, off := 0 },
          dsts := [some 530], srcs := [], mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 2) rfl

theorem code_3 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[3]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.param "_rel_verify_kernel_param_21" false, off := 0 },
          dsts := [some 529], srcs := [], mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 3) rfl

theorem code_4 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[4]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.param "_rel_verify_kernel_param_18" false, off := 0 },
          dsts := [some 528], srcs := [], mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 4) rfl

theorem code_5 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[5]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.param "_rel_verify_kernel_param_7" false, off := 0 },
          dsts := [some 2020], srcs := [], mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 5) rfl

theorem code_6 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[6]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 2025],
          srcs := [PTX.Opnd.paramSym "_rel_verify_kernel_param_1"] } }) :=
  codeSlice_at shardCode_ok (i := 6) rfl

theorem code_7 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[7]? = some (
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 1949 (PTX.Opnd.reg 2025)) }) :=
  codeSlice_at shardCode_ok (i := 7) rfl

theorem code_8 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[8]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 462],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.tid, dim := some (PTX.Dim.x) }] } }) :=
  codeSlice_at shardCode_ok (i := 8) rfl

theorem code_9 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[9]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 3], srcs := [PTX.Opnd.reg 462, PTX.Opnd.imm 32] } }) :=
  codeSlice_at shardCode_ok (i := 9) rfl

theorem code_10 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[10]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 534],
          srcs := [PTX.Opnd.sharedSym 0] } }) :=
  codeSlice_at shardCode_ok (i := 10) rfl

theorem code_11 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[11]? = some (
    { guard := some (3, false),
      op := PTX.Op.tcAlloc (PTX.CtaGroup.one) 534 0 (PTX.Opnd.imm 512) }) :=
  codeSlice_at shardCode_ok (i := 11) rfl

theorem code_12 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[12]? = some (
    { guard := none, op := PTX.Op.barSync (PTX.Opnd.imm 0) true }) :=
  codeSlice_at shardCode_ok (i := 12) rfl

theorem code_13 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[13]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.sharedSym 0, off := 0 }, dsts := [some 463], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 13) rfl

theorem code_14 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[14]? = some (
    { guard := none, op := PTX.Op.barSync (PTX.Opnd.imm 0) true }) :=
  codeSlice_at shardCode_ok (i := 14) rfl

theorem code_15 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[15]? = some (
    { guard := some (3, false), op := PTX.Op.tcRelinquish (PTX.CtaGroup.one) }) :=
  codeSlice_at shardCode_ok (i := 15) rfl

theorem code_16 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[16]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 464], srcs := [PTX.Opnd.reg 462, PTX.Opnd.imm 5] } }) :=
  codeSlice_at shardCode_ok (i := 16) rfl

theorem code_17 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[17]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 465], srcs := [PTX.Opnd.reg 464, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 17) rfl

theorem code_18 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[18]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 4], srcs := [PTX.Opnd.reg 465, PTX.Opnd.imm 4] } }) :=
  codeSlice_at shardCode_ok (i := 18) rfl

theorem code_19 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[19]? = some (
    { guard := some (4, true), op := PTX.Op.bra 2331 false }) :=
  codeSlice_at shardCode_ok (i := 19) rfl

theorem code_20 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[20]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.param "_rel_verify_kernel_param_17" false, off := 0 },
          dsts := [some 527], srcs := [], mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 20) rfl

theorem code_21 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[21]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.param "_rel_verify_kernel_param_16" false, off := 0 },
          dsts := [some 526], srcs := [], mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 21) rfl

theorem code_22 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[22]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.param "_rel_verify_kernel_param_15" false, off := 0 },
          dsts := [some 525], srcs := [], mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 22) rfl

theorem code_23 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[23]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.param "_rel_verify_kernel_param_9" false, off := 0 },
          dsts := [some 2022], srcs := [], mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 23) rfl

theorem code_24 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[24]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.param "_rel_verify_kernel_param_8" false, off := 0 },
          dsts := [some 2021], srcs := [], mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 24) rfl

theorem code_25 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[25]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.param "_rel_verify_kernel_param_6" false, off := 0 },
          dsts := [some 2019], srcs := [], mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 25) rfl

theorem code_26 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[26]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.param "_rel_verify_kernel_param_0" false, off := 0 },
          dsts := [some 2018], srcs := [], mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 26) rfl

theorem code_27 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[27]? = some (
    { guard := none, op := PTX.Op.setMaxReg true 256 }) :=
  codeSlice_at shardCode_ok (i := 27) rfl

theorem code_28 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[28]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 478],
          srcs :=
            [PTX.Opnd.sreg { name := PTX.SRegName.ctaid, dim := some (PTX.Dim.x) }] } }) :=
  codeSlice_at shardCode_ok (i := 28) rfl

theorem code_29 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[29]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 479],
          srcs :=
            [PTX.Opnd.sreg { name := PTX.SRegName.ctaid, dim := some (PTX.Dim.y) }] } }) :=
  codeSlice_at shardCode_ok (i := 29) rfl

theorem code_30 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[30]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 480],
          srcs :=
            [PTX.Opnd.sreg { name := PTX.SRegName.ctaid, dim := some (PTX.Dim.z) }] } }) :=
  codeSlice_at shardCode_ok (i := 30) rfl

theorem code_31 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[31]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 2058], srcs := [PTX.Opnd.reg 480, PTX.Opnd.imm 4] } }) :=
  codeSlice_at shardCode_ok (i := 31) rfl

theorem code_32 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[32]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2055], srcs := [PTX.Opnd.reg 2022, PTX.Opnd.reg 2058] } }) :=
  codeSlice_at shardCode_ok (i := 32) rfl

theorem code_33 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[33]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 610],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 33) rfl

theorem code_34 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[34]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2055 64, off := 0 }, dsts := [some 610], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 34) rfl

theorem code_35 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[35]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2056], srcs := [PTX.Opnd.reg 2055, PTX.Opnd.imm 4] } }) :=
  codeSlice_at shardCode_ok (i := 35) rfl

theorem code_36 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[36]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 611],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 36) rfl

theorem code_37 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[37]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2056 64, off := 0 }, dsts := [some 611], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 37) rfl

theorem code_38 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[38]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 481], srcs := [PTX.Opnd.reg 611, PTX.Opnd.reg 610] } }) :=
  codeSlice_at shardCode_ok (i := 38) rfl

theorem code_39 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[39]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2057], srcs := [PTX.Opnd.reg 2021, PTX.Opnd.reg 2058] } }) :=
  codeSlice_at shardCode_ok (i := 39) rfl

theorem code_40 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[40]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 612],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 40) rfl

theorem code_41 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[41]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2057 64, off := 0 }, dsts := [some 612], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 41) rfl

theorem code_42 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[42]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 482], srcs := [PTX.Opnd.reg 612, PTX.Opnd.reg 481] } }) :=
  codeSlice_at shardCode_ok (i := 42) rfl

theorem code_43 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[43]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 625], srcs := [PTX.Opnd.reg 482, PTX.Opnd.imm (-1023)] } }) :=
  codeSlice_at shardCode_ok (i := 43) rfl

theorem code_44 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[44]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.max false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 626], srcs := [PTX.Opnd.reg 625, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 44) rfl

theorem code_45 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[45]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 483], srcs := [PTX.Opnd.reg 626, PTX.Opnd.imm 7] } }) :=
  codeSlice_at shardCode_ok (i := 45) rfl

theorem code_46 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[46]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 627], srcs := [PTX.Opnd.reg 482, PTX.Opnd.imm 31] } }) :=
  codeSlice_at shardCode_ok (i := 46) rfl

theorem code_47 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[47]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 628], srcs := [PTX.Opnd.reg 627, PTX.Opnd.imm 25] } }) :=
  codeSlice_at shardCode_ok (i := 47) rfl

theorem code_48 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[48]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 629], srcs := [PTX.Opnd.reg 482, PTX.Opnd.reg 628] } }) :=
  codeSlice_at shardCode_ok (i := 48) rfl

theorem code_49 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[49]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 484], srcs := [PTX.Opnd.reg 629, PTX.Opnd.imm 7] } }) :=
  codeSlice_at shardCode_ok (i := 49) rfl

theorem code_50 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[50]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 630], srcs := [PTX.Opnd.reg 612, PTX.Opnd.imm 127] } }) :=
  codeSlice_at shardCode_ok (i := 50) rfl

theorem code_51 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[51]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 631], srcs := [PTX.Opnd.reg 630, PTX.Opnd.imm 31] } }) :=
  codeSlice_at shardCode_ok (i := 51) rfl

theorem code_52 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[52]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 632], srcs := [PTX.Opnd.reg 631, PTX.Opnd.imm 25] } }) :=
  codeSlice_at shardCode_ok (i := 52) rfl

theorem code_53 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[53]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 633], srcs := [PTX.Opnd.reg 630, PTX.Opnd.reg 632] } }) :=
  codeSlice_at shardCode_ok (i := 53) rfl

theorem code_54 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[54]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 634], srcs := [PTX.Opnd.reg 633, PTX.Opnd.imm 7] } }) :=
  codeSlice_at shardCode_ok (i := 54) rfl

theorem code_55 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[55]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 485], srcs := [PTX.Opnd.reg 633, PTX.Opnd.imm (-128)] } }) :=
  codeSlice_at shardCode_ok (i := 55) rfl

theorem code_56 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[56]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 635], srcs := [PTX.Opnd.reg 478] } }) :=
  codeSlice_at shardCode_ok (i := 56) rfl

theorem code_57 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[57]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 636], srcs := [PTX.Opnd.reg 532, PTX.Opnd.reg 635] } }) :=
  codeSlice_at shardCode_ok (i := 57) rfl

theorem code_58 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[58]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 637], srcs := [PTX.Opnd.reg 636, PTX.Opnd.reg 634] } }) :=
  codeSlice_at shardCode_ok (i := 58) rfl

theorem code_59 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[59]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.div, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 486], srcs := [PTX.Opnd.reg 637, PTX.Opnd.reg 532] } }) :=
  codeSlice_at shardCode_ok (i := 59) rfl

theorem code_60 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[60]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.max false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 487], srcs := [PTX.Opnd.reg 486, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 60) rfl

theorem code_61 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[61]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 488], srcs := [PTX.Opnd.reg 462, PTX.Opnd.imm 127] } }) :=
  codeSlice_at shardCode_ok (i := 61) rfl

theorem code_62 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[62]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.bfe, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 638], srcs := [PTX.Opnd.reg 462, PTX.Opnd.imm 3, PTX.Opnd.imm 4] } }) :=
  codeSlice_at shardCode_ok (i := 62) rfl

theorem code_63 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[63]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 639], srcs := [PTX.Opnd.reg 638, PTX.Opnd.imm 48] } }) :=
  codeSlice_at shardCode_ok (i := 63) rfl

theorem code_64 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[64]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 640], srcs := [PTX.Opnd.reg 462, PTX.Opnd.imm 3] } }) :=
  codeSlice_at shardCode_ok (i := 64) rfl

theorem code_65 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[65]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 489], srcs := [PTX.Opnd.reg 640, PTX.Opnd.imm 56] } }) :=
  codeSlice_at shardCode_ok (i := 65) rfl

theorem code_66 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[66]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 16, src := PTX.DType.int (PTX.IType.u) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 182, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 638] } }) :=
  codeSlice_at shardCode_ok (i := 66) rfl

theorem code_67 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[67]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 183], srcs := [PTX.Opnd.reg 182, PTX.Opnd.imm 16] } }) :=
  codeSlice_at shardCode_ok (i := 67) rfl

theorem code_68 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[68]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 184], srcs := [PTX.Opnd.reg 182, PTX.Opnd.imm 32] } }) :=
  codeSlice_at shardCode_ok (i := 68) rfl

theorem code_69 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[69]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 38], srcs := [PTX.Opnd.reg 639, PTX.Opnd.imm 60] } }) :=
  codeSlice_at shardCode_ok (i := 69) rfl

theorem code_70 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[70]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 16, src := PTX.DType.int (PTX.IType.u) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 185, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 639] } }) :=
  codeSlice_at shardCode_ok (i := 70) rfl

theorem code_71 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[71]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.hi), ty := PTX.DType.int (PTX.IType.u) 16, sat := false,
          dsts := [some 186], srcs := [PTX.Opnd.reg 185, PTX.Opnd.imm 10923] } }) :=
  codeSlice_at shardCode_ok (i := 71) rfl

theorem code_72 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[72]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 32, src := PTX.DType.int (PTX.IType.u) 16, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 641, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 186] } }) :=
  codeSlice_at shardCode_ok (i := 72) rfl

theorem code_73 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[73]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.hi), ty := PTX.DType.int (PTX.IType.u) 16, sat := false,
          dsts := [some 187], srcs := [PTX.Opnd.reg 184, PTX.Opnd.imm 10923] } }) :=
  codeSlice_at shardCode_ok (i := 73) rfl

theorem code_74 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[74]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 32, src := PTX.DType.int (PTX.IType.u) 16, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 642, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 187] } }) :=
  codeSlice_at shardCode_ok (i := 74) rfl

theorem code_75 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[75]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.hi), ty := PTX.DType.int (PTX.IType.u) 16, sat := false,
          dsts := [some 188], srcs := [PTX.Opnd.reg 183, PTX.Opnd.imm 10923] } }) :=
  codeSlice_at shardCode_ok (i := 75) rfl

theorem code_76 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[76]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 32, src := PTX.DType.int (PTX.IType.u) 16, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 643, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 188] } }) :=
  codeSlice_at shardCode_ok (i := 76) rfl

theorem code_77 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[77]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.hi), ty := PTX.DType.int (PTX.IType.u) 16, sat := false,
          dsts := [some 189], srcs := [PTX.Opnd.reg 182, PTX.Opnd.imm 10923] } }) :=
  codeSlice_at shardCode_ok (i := 77) rfl

theorem code_78 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[78]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 32, src := PTX.DType.int (PTX.IType.u) 16, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 644, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 189] } }) :=
  codeSlice_at shardCode_ok (i := 78) rfl

theorem code_79 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[79]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 81], srcs := [PTX.Opnd.reg 481, PTX.Opnd.reg 644] } }) :=
  codeSlice_at shardCode_ok (i := 79) rfl

theorem code_80 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[80]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 82], srcs := [PTX.Opnd.reg 481, PTX.Opnd.reg 643] } }) :=
  codeSlice_at shardCode_ok (i := 80) rfl

theorem code_81 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[81]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 83], srcs := [PTX.Opnd.reg 481, PTX.Opnd.reg 642] } }) :=
  codeSlice_at shardCode_ok (i := 81) rfl

theorem code_82 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[82]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 39], srcs := [PTX.Opnd.reg 481, PTX.Opnd.reg 641] } }) :=
  codeSlice_at shardCode_ok (i := 82) rfl

theorem code_83 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[83]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 84],
          srcs := [PTX.Opnd.reg 38, PTX.Opnd.reg 39] } }) :=
  codeSlice_at shardCode_ok (i := 83) rfl

theorem code_84 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[84]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 645], srcs := [PTX.Opnd.reg 610, PTX.Opnd.reg 644] } }) :=
  codeSlice_at shardCode_ok (i := 84) rfl

theorem code_85 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[85]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 646], srcs := [PTX.Opnd.reg 610, PTX.Opnd.reg 643] } }) :=
  codeSlice_at shardCode_ok (i := 85) rfl

theorem code_86 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[86]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 647], srcs := [PTX.Opnd.reg 610, PTX.Opnd.reg 642] } }) :=
  codeSlice_at shardCode_ok (i := 86) rfl

theorem code_87 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[87]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 648], srcs := [PTX.Opnd.reg 610, PTX.Opnd.reg 641] } }) :=
  codeSlice_at shardCode_ok (i := 87) rfl

theorem code_88 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[88]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 2059],
          srcs := [PTX.Opnd.reg 526, PTX.Opnd.reg 648] } }) :=
  codeSlice_at shardCode_ok (i := 88) rfl

theorem code_89 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[89]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 2060],
          srcs := [PTX.Opnd.reg 526, PTX.Opnd.reg 647] } }) :=
  codeSlice_at shardCode_ok (i := 89) rfl

theorem code_90 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[90]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 2061],
          srcs := [PTX.Opnd.reg 526, PTX.Opnd.reg 646] } }) :=
  codeSlice_at shardCode_ok (i := 90) rfl

theorem code_91 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[91]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 2062],
          srcs := [PTX.Opnd.reg 526, PTX.Opnd.reg 645] } }) :=
  codeSlice_at shardCode_ok (i := 91) rfl

theorem code_92 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[92]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 2063], srcs := [PTX.Opnd.reg 2062, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 92) rfl

theorem code_93 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[93]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2064], srcs := [PTX.Opnd.reg 2018, PTX.Opnd.reg 2063] } }) :=
  codeSlice_at shardCode_ok (i := 93) rfl

theorem code_94 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[94]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 2065], srcs := [PTX.Opnd.reg 2061, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 94) rfl

theorem code_95 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[95]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2066], srcs := [PTX.Opnd.reg 2018, PTX.Opnd.reg 2065] } }) :=
  codeSlice_at shardCode_ok (i := 95) rfl

theorem code_96 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[96]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 2067], srcs := [PTX.Opnd.reg 2060, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 96) rfl

theorem code_97 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[97]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2068], srcs := [PTX.Opnd.reg 2018, PTX.Opnd.reg 2067] } }) :=
  codeSlice_at shardCode_ok (i := 97) rfl

theorem code_98 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[98]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 2069], srcs := [PTX.Opnd.reg 2059, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 98) rfl

theorem code_99 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[99]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2070], srcs := [PTX.Opnd.reg 2018, PTX.Opnd.reg 2069] } }) :=
  codeSlice_at shardCode_ok (i := 99) rfl

theorem code_100 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[100]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 490], srcs := [PTX.Opnd.reg 479, PTX.Opnd.imm 6] } }) :=
  codeSlice_at shardCode_ok (i := 100) rfl

theorem code_101 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[101]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 190], srcs := [PTX.Opnd.reg 186, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 101) rfl

theorem code_102 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[102]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 16, sat := false,
          dsts := [some 191], srcs := [PTX.Opnd.reg 185, PTX.Opnd.reg 190] } }) :=
  codeSlice_at shardCode_ok (i := 102) rfl

theorem code_103 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[103]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 192], srcs := [PTX.Opnd.reg 187, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 103) rfl

theorem code_104 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[104]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 16, sat := false,
          dsts := [some 193], srcs := [PTX.Opnd.reg 182, PTX.Opnd.reg 192] } }) :=
  codeSlice_at shardCode_ok (i := 104) rfl

theorem code_105 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[105]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 194], srcs := [PTX.Opnd.reg 188, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 105) rfl

theorem code_106 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[106]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 16, sat := false,
          dsts := [some 195], srcs := [PTX.Opnd.reg 182, PTX.Opnd.reg 194] } }) :=
  codeSlice_at shardCode_ok (i := 106) rfl

theorem code_107 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[107]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 196], srcs := [PTX.Opnd.reg 189, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 107) rfl

theorem code_108 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[108]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 16, sat := false,
          dsts := [some 197], srcs := [PTX.Opnd.reg 182, PTX.Opnd.reg 196] } }) :=
  codeSlice_at shardCode_ok (i := 108) rfl

theorem code_109 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[109]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 32, src := PTX.DType.int (PTX.IType.u) 16, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 649, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 197] } }) :=
  codeSlice_at shardCode_ok (i := 109) rfl

theorem code_110 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[110]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 650], srcs := [PTX.Opnd.reg 649, PTX.Opnd.imm 7] } }) :=
  codeSlice_at shardCode_ok (i := 110) rfl

theorem code_111 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[111]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 32, src := PTX.DType.int (PTX.IType.u) 16, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 651, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 195] } }) :=
  codeSlice_at shardCode_ok (i := 111) rfl

theorem code_112 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[112]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 652], srcs := [PTX.Opnd.reg 651, PTX.Opnd.imm 7] } }) :=
  codeSlice_at shardCode_ok (i := 112) rfl

theorem code_113 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[113]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 32, src := PTX.DType.int (PTX.IType.u) 16, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 653, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 193] } }) :=
  codeSlice_at shardCode_ok (i := 113) rfl

theorem code_114 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[114]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 654], srcs := [PTX.Opnd.reg 653, PTX.Opnd.imm 7] } }) :=
  codeSlice_at shardCode_ok (i := 114) rfl

theorem code_115 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[115]? = some (
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 32, src := PTX.DType.int (PTX.IType.u) 16, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 655, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 191] } }) :=
  codeSlice_at shardCode_ok (i := 115) rfl

theorem code_116 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[116]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 656], srcs := [PTX.Opnd.reg 655, PTX.Opnd.imm 7] } }) :=
  codeSlice_at shardCode_ok (i := 116) rfl

theorem code_117 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[117]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 657], srcs := [PTX.Opnd.reg 490, PTX.Opnd.reg 650] } }) :=
  codeSlice_at shardCode_ok (i := 117) rfl

theorem code_118 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[118]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 658], srcs := [PTX.Opnd.reg 490, PTX.Opnd.reg 652] } }) :=
  codeSlice_at shardCode_ok (i := 118) rfl

theorem code_119 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[119]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 659], srcs := [PTX.Opnd.reg 490, PTX.Opnd.reg 654] } }) :=
  codeSlice_at shardCode_ok (i := 119) rfl

theorem code_120 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[120]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 660], srcs := [PTX.Opnd.reg 490, PTX.Opnd.reg 656] } }) :=
  codeSlice_at shardCode_ok (i := 120) rfl

theorem code_121 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[121]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 661], srcs := [PTX.Opnd.reg 657, PTX.Opnd.imm 7] } }) :=
  codeSlice_at shardCode_ok (i := 121) rfl

theorem code_122 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[122]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 662], srcs := [PTX.Opnd.reg 658, PTX.Opnd.imm 7] } }) :=
  codeSlice_at shardCode_ok (i := 122) rfl

theorem code_123 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[123]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 663], srcs := [PTX.Opnd.reg 659, PTX.Opnd.imm 7] } }) :=
  codeSlice_at shardCode_ok (i := 123) rfl

theorem code_124 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[124]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 664], srcs := [PTX.Opnd.reg 660, PTX.Opnd.imm 7] } }) :=
  codeSlice_at shardCode_ok (i := 124) rfl

theorem code_125 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[125]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 1951],
          srcs := [PTX.Opnd.reg 661, PTX.Opnd.imm 2, PTX.Opnd.reg 2064] } }) :=
  codeSlice_at shardCode_ok (i := 125) rfl

theorem code_126 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[126]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 1952],
          srcs := [PTX.Opnd.reg 662, PTX.Opnd.imm 2, PTX.Opnd.reg 2066] } }) :=
  codeSlice_at shardCode_ok (i := 126) rfl

theorem code_127 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[127]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 1953],
          srcs := [PTX.Opnd.reg 663, PTX.Opnd.imm 2, PTX.Opnd.reg 2068] } }) :=
  codeSlice_at shardCode_ok (i := 127) rfl

theorem code_128 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[128]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 1954],
          srcs := [PTX.Opnd.reg 664, PTX.Opnd.imm 2, PTX.Opnd.reg 2070] } }) :=
  codeSlice_at shardCode_ok (i := 128) rfl

theorem code_129 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[129]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 40], srcs := [PTX.Opnd.reg 464, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 129) rfl

theorem code_130 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[130]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 665, some 41], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 130) rfl

theorem code_131 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[131]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 26],
          srcs := [PTX.Opnd.reg 40, PTX.Opnd.reg 41] } }) :=
  codeSlice_at shardCode_ok (i := 131) rfl

theorem code_132 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[132]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 666],
          srcs := [PTX.Opnd.sharedSym 0] } }) :=
  codeSlice_at shardCode_ok (i := 132) rfl

theorem code_133 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[133]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 613], srcs := [PTX.Opnd.reg 666, PTX.Opnd.imm 213216] } }) :=
  codeSlice_at shardCode_ok (i := 133) rfl

theorem code_134 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[134]? = some (
    { guard := some (26, false), op := PTX.Op.mbarInit 613 0 (PTX.Opnd.imm 1) }) :=
  codeSlice_at shardCode_ok (i := 134) rfl

theorem code_135 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[135]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 667, some 42], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 135) rfl

theorem code_136 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[136]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 27],
          srcs := [PTX.Opnd.reg 40, PTX.Opnd.reg 42] } }) :=
  codeSlice_at shardCode_ok (i := 136) rfl

theorem code_137 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[137]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 614], srcs := [PTX.Opnd.reg 666, PTX.Opnd.imm 213248] } }) :=
  codeSlice_at shardCode_ok (i := 137) rfl

theorem code_138 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[138]? = some (
    { guard := some (27, false), op := PTX.Op.mbarInit 614 0 (PTX.Opnd.imm 1) }) :=
  codeSlice_at shardCode_ok (i := 138) rfl

theorem code_139 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[139]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 668, some 43], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 139) rfl

theorem code_140 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[140]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 28],
          srcs := [PTX.Opnd.reg 40, PTX.Opnd.reg 43] } }) :=
  codeSlice_at shardCode_ok (i := 140) rfl

theorem code_141 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[141]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 615], srcs := [PTX.Opnd.reg 666, PTX.Opnd.imm 213224] } }) :=
  codeSlice_at shardCode_ok (i := 141) rfl

theorem code_142 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[142]? = some (
    { guard := some (28, false), op := PTX.Op.mbarInit 615 0 (PTX.Opnd.imm 1) }) :=
  codeSlice_at shardCode_ok (i := 142) rfl

theorem code_143 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[143]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 669, some 44], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 143) rfl

theorem code_144 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[144]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 29],
          srcs := [PTX.Opnd.reg 40, PTX.Opnd.reg 44] } }) :=
  codeSlice_at shardCode_ok (i := 144) rfl

theorem code_145 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[145]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 616], srcs := [PTX.Opnd.reg 666, PTX.Opnd.imm 213256] } }) :=
  codeSlice_at shardCode_ok (i := 145) rfl

theorem code_146 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[146]? = some (
    { guard := some (29, false), op := PTX.Op.mbarInit 616 0 (PTX.Opnd.imm 1) }) :=
  codeSlice_at shardCode_ok (i := 146) rfl

theorem code_147 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[147]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 670, some 45], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 147) rfl

theorem code_148 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[148]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 30],
          srcs := [PTX.Opnd.reg 40, PTX.Opnd.reg 45] } }) :=
  codeSlice_at shardCode_ok (i := 148) rfl

theorem code_149 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[149]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 617], srcs := [PTX.Opnd.reg 666, PTX.Opnd.imm 213232] } }) :=
  codeSlice_at shardCode_ok (i := 149) rfl

theorem code_150 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[150]? = some (
    { guard := some (30, false), op := PTX.Op.mbarInit 617 0 (PTX.Opnd.imm 1) }) :=
  codeSlice_at shardCode_ok (i := 150) rfl

theorem code_151 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[151]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 671, some 46], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 151) rfl

theorem code_152 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[152]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 31],
          srcs := [PTX.Opnd.reg 40, PTX.Opnd.reg 46] } }) :=
  codeSlice_at shardCode_ok (i := 152) rfl

theorem code_153 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[153]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 618], srcs := [PTX.Opnd.reg 666, PTX.Opnd.imm 213264] } }) :=
  codeSlice_at shardCode_ok (i := 153) rfl

theorem code_154 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[154]? = some (
    { guard := some (31, false), op := PTX.Op.mbarInit 618 0 (PTX.Opnd.imm 1) }) :=
  codeSlice_at shardCode_ok (i := 154) rfl

theorem code_155 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[155]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 672, some 47], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 155) rfl

theorem code_156 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[156]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 32],
          srcs := [PTX.Opnd.reg 40, PTX.Opnd.reg 47] } }) :=
  codeSlice_at shardCode_ok (i := 156) rfl

theorem code_157 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[157]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 619], srcs := [PTX.Opnd.reg 666, PTX.Opnd.imm 213280] } }) :=
  codeSlice_at shardCode_ok (i := 157) rfl

theorem code_158 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[158]? = some (
    { guard := some (32, false), op := PTX.Op.mbarInit 619 0 (PTX.Opnd.imm 1) }) :=
  codeSlice_at shardCode_ok (i := 158) rfl

theorem code_159 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[159]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 673, some 48], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 159) rfl

theorem code_160 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[160]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 33],
          srcs := [PTX.Opnd.reg 40, PTX.Opnd.reg 48] } }) :=
  codeSlice_at shardCode_ok (i := 160) rfl

theorem code_161 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[161]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 620], srcs := [PTX.Opnd.reg 666, PTX.Opnd.imm 213296] } }) :=
  codeSlice_at shardCode_ok (i := 161) rfl

theorem code_162 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[162]? = some (
    { guard := some (33, false), op := PTX.Op.mbarInit 620 0 (PTX.Opnd.imm 1) }) :=
  codeSlice_at shardCode_ok (i := 162) rfl

theorem code_163 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[163]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 674, some 49], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 163) rfl

theorem code_164 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[164]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 34],
          srcs := [PTX.Opnd.reg 40, PTX.Opnd.reg 49] } }) :=
  codeSlice_at shardCode_ok (i := 164) rfl

theorem code_165 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[165]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 621], srcs := [PTX.Opnd.reg 666, PTX.Opnd.imm 213288] } }) :=
  codeSlice_at shardCode_ok (i := 165) rfl

theorem code_166 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[166]? = some (
    { guard := some (34, false), op := PTX.Op.mbarInit 621 0 (PTX.Opnd.imm 1) }) :=
  codeSlice_at shardCode_ok (i := 166) rfl

theorem code_167 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[167]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 675, some 50], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 167) rfl

theorem code_168 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[168]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 35],
          srcs := [PTX.Opnd.reg 40, PTX.Opnd.reg 50] } }) :=
  codeSlice_at shardCode_ok (i := 168) rfl

theorem code_169 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[169]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 622], srcs := [PTX.Opnd.reg 666, PTX.Opnd.imm 213304] } }) :=
  codeSlice_at shardCode_ok (i := 169) rfl

theorem code_170 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[170]? = some (
    { guard := some (35, false), op := PTX.Op.mbarInit 622 0 (PTX.Opnd.imm 1) }) :=
  codeSlice_at shardCode_ok (i := 170) rfl

theorem code_171 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[171]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 676, some 51], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 171) rfl

theorem code_172 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[172]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 36],
          srcs := [PTX.Opnd.reg 40, PTX.Opnd.reg 51] } }) :=
  codeSlice_at shardCode_ok (i := 172) rfl

theorem code_173 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[173]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 623], srcs := [PTX.Opnd.reg 666, PTX.Opnd.imm 213312] } }) :=
  codeSlice_at shardCode_ok (i := 173) rfl

theorem code_174 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[174]? = some (
    { guard := some (36, false), op := PTX.Op.mbarInit 623 0 (PTX.Opnd.imm 1) }) :=
  codeSlice_at shardCode_ok (i := 174) rfl

theorem code_175 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[175]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 677, some 52], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 175) rfl

theorem code_176 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[176]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 37],
          srcs := [PTX.Opnd.reg 40, PTX.Opnd.reg 52] } }) :=
  codeSlice_at shardCode_ok (i := 176) rfl

theorem code_177 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[177]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 624], srcs := [PTX.Opnd.reg 666, PTX.Opnd.imm 213328] } }) :=
  codeSlice_at shardCode_ok (i := 177) rfl

theorem code_178 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[178]? = some (
    { guard := some (37, false), op := PTX.Op.mbarInit 624 0 (PTX.Opnd.imm 1) }) :=
  codeSlice_at shardCode_ok (i := 178) rfl

theorem code_179 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[179]? = some (
    { guard := none,
      op := PTX.Op.fence (PTX.FenceInstr.proxy
          (PTX.ProxyFence.async (some (PTX.StateSpace.shared (PTX.SharedWindow.cta)))) none
          none) }) :=
  codeSlice_at shardCode_ok (i := 179) rfl

theorem code_180 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[180]? = some (
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.imm 0) (PTX.Opnd.imm 128) true }) :=
  codeSlice_at shardCode_ok (i := 180) rfl

theorem code_181 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[181]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 678], srcs := [PTX.Opnd.reg 636, PTX.Opnd.reg 484] } }) :=
  codeSlice_at shardCode_ok (i := 181) rfl

theorem code_182 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[182]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.div, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 679], srcs := [PTX.Opnd.reg 678, PTX.Opnd.reg 532] } }) :=
  codeSlice_at shardCode_ok (i := 182) rfl

theorem code_183 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[183]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.max false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 680], srcs := [PTX.Opnd.reg 679, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 183) rfl

theorem code_184 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[184]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.min false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 492], srcs := [PTX.Opnd.reg 680, PTX.Opnd.reg 487] } }) :=
  codeSlice_at shardCode_ok (i := 184) rfl

theorem code_185 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[185]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.min false, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 493], srcs := [PTX.Opnd.reg 492, PTX.Opnd.imm 3] } }) :=
  codeSlice_at shardCode_ok (i := 185) rfl

theorem code_186 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[186]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 53], srcs := [PTX.Opnd.reg 492, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 186) rfl

theorem code_187 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[187]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1912], srcs := [PTX.Opnd.reg 478, PTX.Opnd.imm 7] } }) :=
  codeSlice_at shardCode_ok (i := 187) rfl

theorem code_188 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[188]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 177], srcs := [PTX.Opnd.reg 488, PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 188) rfl

theorem code_189 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[189]? = some (
    { guard := some (53, true), op := PTX.Op.bra 316 false }) :=
  codeSlice_at shardCode_ok (i := 189) rfl

theorem code_190 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[190]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 691], srcs := [PTX.Opnd.reg 528, PTX.Opnd.reg 480] } }) :=
  codeSlice_at shardCode_ok (i := 190) rfl

theorem code_191 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[191]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 1955],
          srcs := [PTX.Opnd.reg 691, PTX.Opnd.imm 4, PTX.Opnd.reg 2020] } }) :=
  codeSlice_at shardCode_ok (i := 191) rfl

theorem code_192 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[192]? = some (
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.imm 0) (PTX.Opnd.imm 128) true }) :=
  codeSlice_at shardCode_ok (i := 192) rfl

theorem code_193 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[193]? = some (
    { guard := some (177, false),
      op := PTX.Op.mbarArrive 613 0 (PTX.Opnd.imm 65536) (PTX.Opnd.imm 1) false true
        (PTX.MbarScope.cta) none }) :=
  codeSlice_at shardCode_ok (i := 193) rfl

theorem code_194 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[194]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 692], srcs := [PTX.Opnd.reg 1912, PTX.Opnd.imm 6] } }) :=
  codeSlice_at shardCode_ok (i := 194) rfl

theorem code_195 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[195]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 2071],
          srcs := [PTX.Opnd.reg 692, PTX.Opnd.imm 4, PTX.Opnd.reg 1955] } }) :=
  codeSlice_at shardCode_ok (i := 195) rfl

theorem code_196 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[196]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 681],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 196) rfl

theorem code_197 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[197]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2071 64, off := 0 }, dsts := [some 681], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 197) rfl

theorem code_198 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[198]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 494], srcs := [PTX.Opnd.reg 530, PTX.Opnd.reg 479] } }) :=
  codeSlice_at shardCode_ok (i := 198) rfl

theorem code_199 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[199]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 684],
          srcs := [PTX.Opnd.reg 681, PTX.Opnd.reg 529, PTX.Opnd.reg 494] } }) :=
  codeSlice_at shardCode_ok (i := 199) rfl

theorem code_200 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[200]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 495], srcs := [PTX.Opnd.reg 531, PTX.Opnd.reg 479] } }) :=
  codeSlice_at shardCode_ok (i := 200) rfl

theorem code_201 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[201]? = some (
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.imm 0) (PTX.Opnd.imm 128) true }) :=
  codeSlice_at shardCode_ok (i := 201) rfl

theorem code_202 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[202]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 693], srcs := [PTX.Opnd.reg 464, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 202) rfl

theorem code_203 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[203]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 694, some 58], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 203) rfl

theorem code_204 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[204]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 59], srcs := [PTX.Opnd.reg 488, PTX.Opnd.imm 64] } }) :=
  codeSlice_at shardCode_ok (i := 204) rfl

theorem code_205 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[205]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 54],
          srcs := [PTX.Opnd.reg 59, PTX.Opnd.reg 58] } }) :=
  codeSlice_at shardCode_ok (i := 205) rfl

theorem code_206 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[206]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 695], srcs := [PTX.Opnd.reg 693, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 206) rfl

theorem code_207 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[207]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 696], srcs := [PTX.Opnd.reg 695, PTX.Opnd.imm 14] } }) :=
  codeSlice_at shardCode_ok (i := 207) rfl

theorem code_208 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[208]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 682], srcs := [PTX.Opnd.reg 666, PTX.Opnd.reg 696] } }) :=
  codeSlice_at shardCode_ok (i := 208) rfl

theorem code_209 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[209]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 697], srcs := [PTX.Opnd.reg 695, PTX.Opnd.imm 6] } }) :=
  codeSlice_at shardCode_ok (i := 209) rfl

theorem code_210 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[210]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 683], srcs := [PTX.Opnd.reg 697, PTX.Opnd.reg 495] } }) :=
  codeSlice_at shardCode_ok (i := 210) rfl

theorem code_211 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[211]? = some (
    { guard := some (54, false),
      op := PTX.Op.cpTensor false false 682 0 (PTX.Opnd.reg 1949) [PTX.Opnd.reg 683, PTX.Opnd.reg
          684] 613 0 none (PTX.TensorMode.tile) none }) :=
  codeSlice_at shardCode_ok (i := 211) rfl

theorem code_212 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[212]? = some (
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.imm 0) (PTX.Opnd.imm 128) true }) :=
  codeSlice_at shardCode_ok (i := 212) rfl

theorem code_213 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[213]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 698, some 60], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 213) rfl

theorem code_214 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[214]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 55],
          srcs := [PTX.Opnd.reg 59, PTX.Opnd.reg 60] } }) :=
  codeSlice_at shardCode_ok (i := 214) rfl

theorem code_215 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[215]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 685], srcs := [PTX.Opnd.reg 682, PTX.Opnd.imm 98304] } }) :=
  codeSlice_at shardCode_ok (i := 215) rfl

theorem code_216 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[216]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 686], srcs := [PTX.Opnd.reg 683, PTX.Opnd.imm 128] } }) :=
  codeSlice_at shardCode_ok (i := 216) rfl

theorem code_217 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[217]? = some (
    { guard := some (55, false),
      op := PTX.Op.cpTensor false false 685 0 (PTX.Opnd.reg 1949) [PTX.Opnd.reg 686, PTX.Opnd.reg
          684] 613 0 none (PTX.TensorMode.tile) none }) :=
  codeSlice_at shardCode_ok (i := 217) rfl

theorem code_218 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[218]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2072], srcs := [PTX.Opnd.reg 2071, PTX.Opnd.imm 4] } }) :=
  codeSlice_at shardCode_ok (i := 218) rfl

theorem code_219 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[219]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 687],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 219) rfl

theorem code_220 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[220]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2072 64, off := 0 }, dsts := [some 687], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 220) rfl

theorem code_221 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[221]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 689],
          srcs := [PTX.Opnd.reg 687, PTX.Opnd.reg 529, PTX.Opnd.reg 494] } }) :=
  codeSlice_at shardCode_ok (i := 221) rfl

theorem code_222 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[222]? = some (
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.imm 0) (PTX.Opnd.imm 128) true }) :=
  codeSlice_at shardCode_ok (i := 222) rfl

theorem code_223 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[223]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 699, some 61], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 223) rfl

theorem code_224 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[224]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 56],
          srcs := [PTX.Opnd.reg 59, PTX.Opnd.reg 61] } }) :=
  codeSlice_at shardCode_ok (i := 224) rfl

theorem code_225 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[225]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 688], srcs := [PTX.Opnd.reg 682, PTX.Opnd.imm 8192] } }) :=
  codeSlice_at shardCode_ok (i := 225) rfl

theorem code_226 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[226]? = some (
    { guard := some (56, false),
      op := PTX.Op.cpTensor false false 688 0 (PTX.Opnd.reg 1949) [PTX.Opnd.reg 683, PTX.Opnd.reg
          689] 613 0 none (PTX.TensorMode.tile) none }) :=
  codeSlice_at shardCode_ok (i := 226) rfl

theorem code_227 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[227]? = some (
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.imm 0) (PTX.Opnd.imm 128) true }) :=
  codeSlice_at shardCode_ok (i := 227) rfl

theorem code_228 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[228]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 700, some 62], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 228) rfl

theorem code_229 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[229]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 57],
          srcs := [PTX.Opnd.reg 59, PTX.Opnd.reg 62] } }) :=
  codeSlice_at shardCode_ok (i := 229) rfl

theorem code_230 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[230]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 690], srcs := [PTX.Opnd.reg 682, PTX.Opnd.imm 106496] } }) :=
  codeSlice_at shardCode_ok (i := 230) rfl

theorem code_231 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[231]? = some (
    { guard := some (57, false),
      op := PTX.Op.cpTensor false false 690 0 (PTX.Opnd.reg 1949) [PTX.Opnd.reg 686, PTX.Opnd.reg
          689] 613 0 none (PTX.TensorMode.tile) none }) :=
  codeSlice_at shardCode_ok (i := 231) rfl

theorem code_232 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[232]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 63], srcs := [PTX.Opnd.reg 492, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 232) rfl

theorem code_233 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[233]? = some (
    { guard := some (63, false), op := PTX.Op.bra 316 false }) :=
  codeSlice_at shardCode_ok (i := 233) rfl

theorem code_234 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[234]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 711], srcs := [PTX.Opnd.reg 532, PTX.Opnd.reg 478] } }) :=
  codeSlice_at shardCode_ok (i := 234) rfl

theorem code_235 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[235]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 712], srcs := [PTX.Opnd.reg 711, PTX.Opnd.imm 7] } }) :=
  codeSlice_at shardCode_ok (i := 235) rfl

theorem code_236 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[236]? = some (
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.imm 0) (PTX.Opnd.imm 128) true }) :=
  codeSlice_at shardCode_ok (i := 236) rfl

theorem code_237 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[237]? = some (
    { guard := some (177, false),
      op := PTX.Op.mbarArrive 615 0 (PTX.Opnd.imm 65536) (PTX.Opnd.imm 1) false true
        (PTX.MbarScope.cta) none }) :=
  codeSlice_at shardCode_ok (i := 237) rfl

theorem code_238 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[238]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 713], srcs := [PTX.Opnd.reg 712, PTX.Opnd.imm 6] } }) :=
  codeSlice_at shardCode_ok (i := 238) rfl

theorem code_239 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[239]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 2073],
          srcs := [PTX.Opnd.reg 713, PTX.Opnd.imm 4, PTX.Opnd.reg 1955] } }) :=
  codeSlice_at shardCode_ok (i := 239) rfl

theorem code_240 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[240]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 701],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 240) rfl

theorem code_241 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[241]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2073 64, off := 0 }, dsts := [some 701], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 241) rfl

theorem code_242 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[242]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 704],
          srcs := [PTX.Opnd.reg 701, PTX.Opnd.reg 529, PTX.Opnd.reg 494] } }) :=
  codeSlice_at shardCode_ok (i := 242) rfl

theorem code_243 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[243]? = some (
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.imm 0) (PTX.Opnd.imm 128) true }) :=
  codeSlice_at shardCode_ok (i := 243) rfl

theorem code_244 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[244]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 714], srcs := [PTX.Opnd.reg 464, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 244) rfl

theorem code_245 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[245]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 715, some 68], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 245) rfl

theorem code_246 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[246]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 64],
          srcs := [PTX.Opnd.reg 59, PTX.Opnd.reg 68] } }) :=
  codeSlice_at shardCode_ok (i := 246) rfl

theorem code_247 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[247]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 716], srcs := [PTX.Opnd.reg 714, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 247) rfl

theorem code_248 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[248]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 717], srcs := [PTX.Opnd.reg 716, PTX.Opnd.imm 14] } }) :=
  codeSlice_at shardCode_ok (i := 248) rfl

theorem code_249 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[249]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 718], srcs := [PTX.Opnd.reg 666, PTX.Opnd.reg 717] } }) :=
  codeSlice_at shardCode_ok (i := 249) rfl

theorem code_250 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[250]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 702], srcs := [PTX.Opnd.reg 718, PTX.Opnd.imm 32768] } }) :=
  codeSlice_at shardCode_ok (i := 250) rfl

theorem code_251 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[251]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 719], srcs := [PTX.Opnd.reg 716, PTX.Opnd.imm 6] } }) :=
  codeSlice_at shardCode_ok (i := 251) rfl

theorem code_252 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[252]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 703], srcs := [PTX.Opnd.reg 719, PTX.Opnd.reg 495] } }) :=
  codeSlice_at shardCode_ok (i := 252) rfl

theorem code_253 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[253]? = some (
    { guard := some (64, false),
      op := PTX.Op.cpTensor false false 702 0 (PTX.Opnd.reg 1949) [PTX.Opnd.reg 703, PTX.Opnd.reg
          704] 615 0 none (PTX.TensorMode.tile) none }) :=
  codeSlice_at shardCode_ok (i := 253) rfl

theorem code_254 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[254]? = some (
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.imm 0) (PTX.Opnd.imm 128) true }) :=
  codeSlice_at shardCode_ok (i := 254) rfl

theorem code_255 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[255]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 720, some 69], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 255) rfl

theorem code_256 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[256]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 65],
          srcs := [PTX.Opnd.reg 59, PTX.Opnd.reg 69] } }) :=
  codeSlice_at shardCode_ok (i := 256) (by kernel_rfl)

theorem code_257 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[257]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 705], srcs := [PTX.Opnd.reg 718, PTX.Opnd.imm 131072] } }) :=
  codeSlice_at shardCode_ok (i := 257) (by kernel_rfl)

theorem code_258 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[258]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 706], srcs := [PTX.Opnd.reg 703, PTX.Opnd.imm 128] } }) :=
  codeSlice_at shardCode_ok (i := 258) (by kernel_rfl)

theorem code_259 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[259]? = some (
    { guard := some (65, false),
      op := PTX.Op.cpTensor false false 705 0 (PTX.Opnd.reg 1949) [PTX.Opnd.reg 706, PTX.Opnd.reg
          704] 615 0 none (PTX.TensorMode.tile) none }) :=
  codeSlice_at shardCode_ok (i := 259) (by kernel_rfl)

theorem code_260 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[260]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2074], srcs := [PTX.Opnd.reg 2073, PTX.Opnd.imm 4] } }) :=
  codeSlice_at shardCode_ok (i := 260) (by kernel_rfl)

theorem code_261 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[261]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 707],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 261) (by kernel_rfl)

theorem code_262 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[262]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2074 64, off := 0 }, dsts := [some 707], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 262) (by kernel_rfl)

theorem code_263 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[263]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 709],
          srcs := [PTX.Opnd.reg 707, PTX.Opnd.reg 529, PTX.Opnd.reg 494] } }) :=
  codeSlice_at shardCode_ok (i := 263) (by kernel_rfl)

theorem code_264 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[264]? = some (
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.imm 0) (PTX.Opnd.imm 128) true }) :=
  codeSlice_at shardCode_ok (i := 264) (by kernel_rfl)

theorem code_265 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[265]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 721, some 70], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 265) (by kernel_rfl)

theorem code_266 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[266]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 66],
          srcs := [PTX.Opnd.reg 59, PTX.Opnd.reg 70] } }) :=
  codeSlice_at shardCode_ok (i := 266) (by kernel_rfl)

theorem code_267 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[267]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 708], srcs := [PTX.Opnd.reg 718, PTX.Opnd.imm 40960] } }) :=
  codeSlice_at shardCode_ok (i := 267) (by kernel_rfl)

theorem code_268 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[268]? = some (
    { guard := some (66, false),
      op := PTX.Op.cpTensor false false 708 0 (PTX.Opnd.reg 1949) [PTX.Opnd.reg 703, PTX.Opnd.reg
          709] 615 0 none (PTX.TensorMode.tile) none }) :=
  codeSlice_at shardCode_ok (i := 268) (by kernel_rfl)

theorem code_269 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[269]? = some (
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.imm 0) (PTX.Opnd.imm 128) true }) :=
  codeSlice_at shardCode_ok (i := 269) (by kernel_rfl)

theorem code_270 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[270]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 722, some 71], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 270) (by kernel_rfl)

theorem code_271 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[271]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 67],
          srcs := [PTX.Opnd.reg 59, PTX.Opnd.reg 71] } }) :=
  codeSlice_at shardCode_ok (i := 271) (by kernel_rfl)

theorem code_272 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[272]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 710], srcs := [PTX.Opnd.reg 718, PTX.Opnd.imm 139264] } }) :=
  codeSlice_at shardCode_ok (i := 272) (by kernel_rfl)

theorem code_273 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[273]? = some (
    { guard := some (67, false),
      op := PTX.Op.cpTensor false false 710 0 (PTX.Opnd.reg 1949) [PTX.Opnd.reg 706, PTX.Opnd.reg
          709] 615 0 none (PTX.TensorMode.tile) none }) :=
  codeSlice_at shardCode_ok (i := 273) (by kernel_rfl)

theorem code_274 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[274]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 72], srcs := [PTX.Opnd.reg 492, PTX.Opnd.imm 3] } }) :=
  codeSlice_at shardCode_ok (i := 274) (by kernel_rfl)

theorem code_275 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[275]? = some (
    { guard := some (72, false), op := PTX.Op.bra 316 false }) :=
  codeSlice_at shardCode_ok (i := 275) (by kernel_rfl)

theorem code_276 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[276]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 733], srcs := [PTX.Opnd.reg 532, PTX.Opnd.imm 8] } }) :=
  codeSlice_at shardCode_ok (i := 276) (by kernel_rfl)

theorem code_277 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[277]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 734], srcs := [PTX.Opnd.reg 733, PTX.Opnd.reg 1912] } }) :=
  codeSlice_at shardCode_ok (i := 277) (by kernel_rfl)

theorem code_278 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[278]? = some (
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.imm 0) (PTX.Opnd.imm 128) true }) :=
  codeSlice_at shardCode_ok (i := 278) (by kernel_rfl)

theorem code_279 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[279]? = some (
    { guard := some (177, false),
      op := PTX.Op.mbarArrive 617 0 (PTX.Opnd.imm 65536) (PTX.Opnd.imm 1) false true
        (PTX.MbarScope.cta) none }) :=
  codeSlice_at shardCode_ok (i := 279) (by kernel_rfl)

theorem code_280 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[280]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 735], srcs := [PTX.Opnd.reg 734, PTX.Opnd.imm 6] } }) :=
  codeSlice_at shardCode_ok (i := 280) (by kernel_rfl)

theorem code_281 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[281]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 2075],
          srcs := [PTX.Opnd.reg 735, PTX.Opnd.imm 4, PTX.Opnd.reg 1955] } }) :=
  codeSlice_at shardCode_ok (i := 281) (by kernel_rfl)

theorem code_282 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[282]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 723],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 282) (by kernel_rfl)

theorem code_283 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[283]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2075 64, off := 0 }, dsts := [some 723], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 283) (by kernel_rfl)

theorem code_284 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[284]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 726],
          srcs := [PTX.Opnd.reg 723, PTX.Opnd.reg 529, PTX.Opnd.reg 494] } }) :=
  codeSlice_at shardCode_ok (i := 284) (by kernel_rfl)

theorem code_285 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[285]? = some (
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.imm 0) (PTX.Opnd.imm 128) true }) :=
  codeSlice_at shardCode_ok (i := 285) (by kernel_rfl)

theorem code_286 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[286]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 736], srcs := [PTX.Opnd.reg 464, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 286) (by kernel_rfl)

theorem code_287 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[287]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 737, some 77], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 287) (by kernel_rfl)

theorem code_288 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[288]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 73],
          srcs := [PTX.Opnd.reg 59, PTX.Opnd.reg 77] } }) :=
  codeSlice_at shardCode_ok (i := 288) (by kernel_rfl)

theorem code_289 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[289]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 738], srcs := [PTX.Opnd.reg 736, PTX.Opnd.imm 1] } }) :=
  codeSlice_at shardCode_ok (i := 289) (by kernel_rfl)

theorem code_290 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[290]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 739], srcs := [PTX.Opnd.reg 738, PTX.Opnd.imm 14] } }) :=
  codeSlice_at shardCode_ok (i := 290) (by kernel_rfl)

theorem code_291 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[291]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 740], srcs := [PTX.Opnd.reg 666, PTX.Opnd.reg 739] } }) :=
  codeSlice_at shardCode_ok (i := 291) (by kernel_rfl)

theorem code_292 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[292]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 724], srcs := [PTX.Opnd.reg 740, PTX.Opnd.imm 65536] } }) :=
  codeSlice_at shardCode_ok (i := 292) (by kernel_rfl)

theorem code_293 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[293]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 741], srcs := [PTX.Opnd.reg 738, PTX.Opnd.imm 6] } }) :=
  codeSlice_at shardCode_ok (i := 293) (by kernel_rfl)

theorem code_294 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[294]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 725], srcs := [PTX.Opnd.reg 741, PTX.Opnd.reg 495] } }) :=
  codeSlice_at shardCode_ok (i := 294) (by kernel_rfl)

theorem code_295 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[295]? = some (
    { guard := some (73, false),
      op := PTX.Op.cpTensor false false 724 0 (PTX.Opnd.reg 1949) [PTX.Opnd.reg 725, PTX.Opnd.reg
          726] 617 0 none (PTX.TensorMode.tile) none }) :=
  codeSlice_at shardCode_ok (i := 295) (by kernel_rfl)

theorem code_296 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[296]? = some (
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.imm 0) (PTX.Opnd.imm 128) true }) :=
  codeSlice_at shardCode_ok (i := 296) (by kernel_rfl)

theorem code_297 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[297]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 742, some 78], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 297) (by kernel_rfl)

theorem code_298 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[298]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 74],
          srcs := [PTX.Opnd.reg 59, PTX.Opnd.reg 78] } }) :=
  codeSlice_at shardCode_ok (i := 298) (by kernel_rfl)

theorem code_299 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[299]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 727], srcs := [PTX.Opnd.reg 740, PTX.Opnd.imm 163840] } }) :=
  codeSlice_at shardCode_ok (i := 299) (by kernel_rfl)

theorem code_300 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[300]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 728], srcs := [PTX.Opnd.reg 725, PTX.Opnd.imm 128] } }) :=
  codeSlice_at shardCode_ok (i := 300) (by kernel_rfl)

theorem code_301 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[301]? = some (
    { guard := some (74, false),
      op := PTX.Op.cpTensor false false 727 0 (PTX.Opnd.reg 1949) [PTX.Opnd.reg 728, PTX.Opnd.reg
          726] 617 0 none (PTX.TensorMode.tile) none }) :=
  codeSlice_at shardCode_ok (i := 301) (by kernel_rfl)

theorem code_302 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[302]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2076], srcs := [PTX.Opnd.reg 2075, PTX.Opnd.imm 4] } }) :=
  codeSlice_at shardCode_ok (i := 302) (by kernel_rfl)

theorem code_303 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[303]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 729],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 303) (by kernel_rfl)

theorem code_304 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[304]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2076 64, off := 0 }, dsts := [some 729], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 304) (by kernel_rfl)

theorem code_305 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[305]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 731],
          srcs := [PTX.Opnd.reg 729, PTX.Opnd.reg 529, PTX.Opnd.reg 494] } }) :=
  codeSlice_at shardCode_ok (i := 305) (by kernel_rfl)

theorem code_306 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[306]? = some (
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.imm 0) (PTX.Opnd.imm 128) true }) :=
  codeSlice_at shardCode_ok (i := 306) (by kernel_rfl)

theorem code_307 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[307]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 743, some 79], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 307) (by kernel_rfl)

theorem code_308 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[308]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 75],
          srcs := [PTX.Opnd.reg 59, PTX.Opnd.reg 79] } }) :=
  codeSlice_at shardCode_ok (i := 308) (by kernel_rfl)

theorem code_309 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[309]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 730], srcs := [PTX.Opnd.reg 740, PTX.Opnd.imm 73728] } }) :=
  codeSlice_at shardCode_ok (i := 309) (by kernel_rfl)

theorem code_310 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[310]? = some (
    { guard := some (75, false),
      op := PTX.Op.cpTensor false false 730 0 (PTX.Opnd.reg 1949) [PTX.Opnd.reg 725, PTX.Opnd.reg
          731] 617 0 none (PTX.TensorMode.tile) none }) :=
  codeSlice_at shardCode_ok (i := 310) (by kernel_rfl)

theorem code_311 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[311]? = some (
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.imm 0) (PTX.Opnd.imm 128) true }) :=
  codeSlice_at shardCode_ok (i := 311) (by kernel_rfl)

theorem code_312 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[312]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 744, some 80], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeSlice_at shardCode_ok (i := 312) (by kernel_rfl)

theorem code_313 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[313]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 76],
          srcs := [PTX.Opnd.reg 59, PTX.Opnd.reg 80] } }) :=
  codeSlice_at shardCode_ok (i := 313) (by kernel_rfl)

theorem code_314 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[314]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 732], srcs := [PTX.Opnd.reg 740, PTX.Opnd.imm 172032] } }) :=
  codeSlice_at shardCode_ok (i := 314) (by kernel_rfl)

theorem code_315 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[315]? = some (
    { guard := some (76, false),
      op := PTX.Op.cpTensor false false 732 0 (PTX.Opnd.reg 1949) [PTX.Opnd.reg 728, PTX.Opnd.reg
          731] 617 0 none (PTX.TensorMode.tile) none }) :=
  codeSlice_at shardCode_ok (i := 315) (by kernel_rfl)

theorem code_316 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[316]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.param "_rel_verify_kernel_param_25" false, off := 0 },
          dsts := [some 533], srcs := [], mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 316) (by kernel_rfl)

theorem code_317 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[317]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.param "_rel_verify_kernel_param_11" false, off := 0 },
          dsts := [some 2024], srcs := [], mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 317) (by kernel_rfl)

theorem code_318 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[318]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.param "_rel_verify_kernel_param_10" false, off := 0 },
          dsts := [some 2023], srcs := [], mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 318) (by kernel_rfl)

theorem code_319 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[319]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 491], srcs := [PTX.Opnd.reg 463, PTX.Opnd.imm 256] } }) :=
  codeSlice_at shardCode_ok (i := 319) (by kernel_rfl)

theorem code_320 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[320]? = some (
    { guard := none, op := PTX.Op.misc (PTX.MiscInstr.gridDep true) }) :=
  codeSlice_at shardCode_ok (i := 320) (by kernel_rfl)

theorem code_321 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[321]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 2205], srcs := [PTX.Opnd.reg 489, PTX.Opnd.imm 2] } }) :=
  codeSlice_at shardCode_ok (i := 321) (by kernel_rfl)

theorem code_322 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[322]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2077], srcs := [PTX.Opnd.reg 1951, PTX.Opnd.reg 2205] } }) :=
  codeSlice_at shardCode_ok (i := 322) (by kernel_rfl)

theorem code_323 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[323]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2078], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 2] } }) :=
  codeSlice_at shardCode_ok (i := 323) (by kernel_rfl)

theorem code_324 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[324]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2079], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 4] } }) :=
  codeSlice_at shardCode_ok (i := 324) (by kernel_rfl)

theorem code_325 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[325]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2080], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 6] } }) :=
  codeSlice_at shardCode_ok (i := 325) (by kernel_rfl)

theorem code_326 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[326]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2081], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 8] } }) :=
  codeSlice_at shardCode_ok (i := 326) (by kernel_rfl)

theorem code_327 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[327]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2082], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 10] } }) :=
  codeSlice_at shardCode_ok (i := 327) (by kernel_rfl)

theorem code_328 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[328]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2083], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 12] } }) :=
  codeSlice_at shardCode_ok (i := 328) (by kernel_rfl)

theorem code_329 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[329]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2084], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 14] } }) :=
  codeSlice_at shardCode_ok (i := 329) (by kernel_rfl)

theorem code_330 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[330]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2085], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 128] } }) :=
  codeSlice_at shardCode_ok (i := 330) (by kernel_rfl)

theorem code_331 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[331]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2086], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 130] } }) :=
  codeSlice_at shardCode_ok (i := 331) (by kernel_rfl)

theorem code_332 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[332]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2087], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 132] } }) :=
  codeSlice_at shardCode_ok (i := 332) (by kernel_rfl)

theorem code_333 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[333]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2088], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 134] } }) :=
  codeSlice_at shardCode_ok (i := 333) (by kernel_rfl)

theorem code_334 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[334]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2089], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 136] } }) :=
  codeSlice_at shardCode_ok (i := 334) (by kernel_rfl)

theorem code_335 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[335]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2090], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 138] } }) :=
  codeSlice_at shardCode_ok (i := 335) (by kernel_rfl)

theorem code_336 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[336]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2091], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 140] } }) :=
  codeSlice_at shardCode_ok (i := 336) (by kernel_rfl)

theorem code_337 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[337]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2092], srcs := [PTX.Opnd.reg 2077, PTX.Opnd.imm 142] } }) :=
  codeSlice_at shardCode_ok (i := 337) (by kernel_rfl)

theorem code_338 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[338]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2093], srcs := [PTX.Opnd.reg 1952, PTX.Opnd.reg 2205] } }) :=
  codeSlice_at shardCode_ok (i := 338) (by kernel_rfl)

theorem code_339 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[339]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2094], srcs := [PTX.Opnd.reg 2093, PTX.Opnd.imm 2] } }) :=
  codeSlice_at shardCode_ok (i := 339) (by kernel_rfl)

theorem code_340 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[340]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2095], srcs := [PTX.Opnd.reg 2093, PTX.Opnd.imm 4] } }) :=
  codeSlice_at shardCode_ok (i := 340) (by kernel_rfl)

theorem code_341 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[341]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2096], srcs := [PTX.Opnd.reg 2093, PTX.Opnd.imm 6] } }) :=
  codeSlice_at shardCode_ok (i := 341) (by kernel_rfl)

theorem code_342 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[342]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2097], srcs := [PTX.Opnd.reg 2093, PTX.Opnd.imm 8] } }) :=
  codeSlice_at shardCode_ok (i := 342) (by kernel_rfl)

theorem code_343 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[343]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2098], srcs := [PTX.Opnd.reg 2093, PTX.Opnd.imm 10] } }) :=
  codeSlice_at shardCode_ok (i := 343) (by kernel_rfl)

theorem code_344 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[344]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2099], srcs := [PTX.Opnd.reg 2093, PTX.Opnd.imm 12] } }) :=
  codeSlice_at shardCode_ok (i := 344) (by kernel_rfl)

theorem code_345 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[345]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2100], srcs := [PTX.Opnd.reg 2093, PTX.Opnd.imm 14] } }) :=
  codeSlice_at shardCode_ok (i := 345) (by kernel_rfl)

theorem code_346 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[346]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2101], srcs := [PTX.Opnd.reg 2093, PTX.Opnd.imm 128] } }) :=
  codeSlice_at shardCode_ok (i := 346) (by kernel_rfl)

theorem code_347 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[347]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2102], srcs := [PTX.Opnd.reg 2093, PTX.Opnd.imm 130] } }) :=
  codeSlice_at shardCode_ok (i := 347) (by kernel_rfl)

theorem code_348 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[348]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2103], srcs := [PTX.Opnd.reg 2093, PTX.Opnd.imm 132] } }) :=
  codeSlice_at shardCode_ok (i := 348) (by kernel_rfl)

theorem code_349 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[349]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2104], srcs := [PTX.Opnd.reg 2093, PTX.Opnd.imm 134] } }) :=
  codeSlice_at shardCode_ok (i := 349) (by kernel_rfl)

theorem code_350 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[350]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2105], srcs := [PTX.Opnd.reg 2093, PTX.Opnd.imm 136] } }) :=
  codeSlice_at shardCode_ok (i := 350) (by kernel_rfl)

theorem code_351 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[351]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2106], srcs := [PTX.Opnd.reg 2093, PTX.Opnd.imm 138] } }) :=
  codeSlice_at shardCode_ok (i := 351) (by kernel_rfl)

theorem code_352 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[352]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2107], srcs := [PTX.Opnd.reg 2093, PTX.Opnd.imm 140] } }) :=
  codeSlice_at shardCode_ok (i := 352) (by kernel_rfl)

theorem code_353 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[353]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2108], srcs := [PTX.Opnd.reg 2093, PTX.Opnd.imm 142] } }) :=
  codeSlice_at shardCode_ok (i := 353) (by kernel_rfl)

theorem code_354 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[354]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2109], srcs := [PTX.Opnd.reg 1953, PTX.Opnd.reg 2205] } }) :=
  codeSlice_at shardCode_ok (i := 354) (by kernel_rfl)

theorem code_355 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[355]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2110], srcs := [PTX.Opnd.reg 2109, PTX.Opnd.imm 2] } }) :=
  codeSlice_at shardCode_ok (i := 355) (by kernel_rfl)

theorem code_356 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[356]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2111], srcs := [PTX.Opnd.reg 2109, PTX.Opnd.imm 4] } }) :=
  codeSlice_at shardCode_ok (i := 356) (by kernel_rfl)

theorem code_357 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[357]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2112], srcs := [PTX.Opnd.reg 2109, PTX.Opnd.imm 6] } }) :=
  codeSlice_at shardCode_ok (i := 357) (by kernel_rfl)

theorem code_358 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[358]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2113], srcs := [PTX.Opnd.reg 2109, PTX.Opnd.imm 8] } }) :=
  codeSlice_at shardCode_ok (i := 358) (by kernel_rfl)

theorem code_359 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[359]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2114], srcs := [PTX.Opnd.reg 2109, PTX.Opnd.imm 10] } }) :=
  codeSlice_at shardCode_ok (i := 359) (by kernel_rfl)

theorem code_360 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[360]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2115], srcs := [PTX.Opnd.reg 2109, PTX.Opnd.imm 12] } }) :=
  codeSlice_at shardCode_ok (i := 360) (by kernel_rfl)

theorem code_361 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[361]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2116], srcs := [PTX.Opnd.reg 2109, PTX.Opnd.imm 14] } }) :=
  codeSlice_at shardCode_ok (i := 361) (by kernel_rfl)

theorem code_362 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[362]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2117], srcs := [PTX.Opnd.reg 2109, PTX.Opnd.imm 128] } }) :=
  codeSlice_at shardCode_ok (i := 362) (by kernel_rfl)

theorem code_363 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[363]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2118], srcs := [PTX.Opnd.reg 2109, PTX.Opnd.imm 130] } }) :=
  codeSlice_at shardCode_ok (i := 363) (by kernel_rfl)

theorem code_364 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[364]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2119], srcs := [PTX.Opnd.reg 2109, PTX.Opnd.imm 132] } }) :=
  codeSlice_at shardCode_ok (i := 364) (by kernel_rfl)

theorem code_365 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[365]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2120], srcs := [PTX.Opnd.reg 2109, PTX.Opnd.imm 134] } }) :=
  codeSlice_at shardCode_ok (i := 365) (by kernel_rfl)

theorem code_366 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[366]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2121], srcs := [PTX.Opnd.reg 2109, PTX.Opnd.imm 136] } }) :=
  codeSlice_at shardCode_ok (i := 366) (by kernel_rfl)

theorem code_367 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[367]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2122], srcs := [PTX.Opnd.reg 2109, PTX.Opnd.imm 138] } }) :=
  codeSlice_at shardCode_ok (i := 367) (by kernel_rfl)

theorem code_368 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[368]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2123], srcs := [PTX.Opnd.reg 2109, PTX.Opnd.imm 140] } }) :=
  codeSlice_at shardCode_ok (i := 368) (by kernel_rfl)

theorem code_369 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[369]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2124], srcs := [PTX.Opnd.reg 2109, PTX.Opnd.imm 142] } }) :=
  codeSlice_at shardCode_ok (i := 369) (by kernel_rfl)

theorem code_370 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[370]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2125], srcs := [PTX.Opnd.reg 1954, PTX.Opnd.reg 2205] } }) :=
  codeSlice_at shardCode_ok (i := 370) (by kernel_rfl)

theorem code_371 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[371]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2126], srcs := [PTX.Opnd.reg 2125, PTX.Opnd.imm 2] } }) :=
  codeSlice_at shardCode_ok (i := 371) (by kernel_rfl)

theorem code_372 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[372]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2127], srcs := [PTX.Opnd.reg 2125, PTX.Opnd.imm 4] } }) :=
  codeSlice_at shardCode_ok (i := 372) (by kernel_rfl)

theorem code_373 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[373]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2128], srcs := [PTX.Opnd.reg 2125, PTX.Opnd.imm 6] } }) :=
  codeSlice_at shardCode_ok (i := 373) (by kernel_rfl)

theorem code_374 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[374]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2129], srcs := [PTX.Opnd.reg 2125, PTX.Opnd.imm 8] } }) :=
  codeSlice_at shardCode_ok (i := 374) (by kernel_rfl)

theorem code_375 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[375]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2130], srcs := [PTX.Opnd.reg 2125, PTX.Opnd.imm 10] } }) :=
  codeSlice_at shardCode_ok (i := 375) (by kernel_rfl)

theorem code_376 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[376]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2131], srcs := [PTX.Opnd.reg 2125, PTX.Opnd.imm 12] } }) :=
  codeSlice_at shardCode_ok (i := 376) (by kernel_rfl)

theorem code_377 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[377]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2132], srcs := [PTX.Opnd.reg 2125, PTX.Opnd.imm 14] } }) :=
  codeSlice_at shardCode_ok (i := 377) (by kernel_rfl)

theorem code_378 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[378]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2133], srcs := [PTX.Opnd.reg 2125, PTX.Opnd.imm 128] } }) :=
  codeSlice_at shardCode_ok (i := 378) (by kernel_rfl)

theorem code_379 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[379]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2134], srcs := [PTX.Opnd.reg 2125, PTX.Opnd.imm 130] } }) :=
  codeSlice_at shardCode_ok (i := 379) (by kernel_rfl)

theorem code_380 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[380]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2135], srcs := [PTX.Opnd.reg 2125, PTX.Opnd.imm 132] } }) :=
  codeSlice_at shardCode_ok (i := 380) (by kernel_rfl)

theorem code_381 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[381]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2136], srcs := [PTX.Opnd.reg 2125, PTX.Opnd.imm 134] } }) :=
  codeSlice_at shardCode_ok (i := 381) (by kernel_rfl)

theorem code_382 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[382]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2137], srcs := [PTX.Opnd.reg 2125, PTX.Opnd.imm 136] } }) :=
  codeSlice_at shardCode_ok (i := 382) (by kernel_rfl)

theorem code_383 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[383]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2138], srcs := [PTX.Opnd.reg 2125, PTX.Opnd.imm 138] } }) :=
  codeSlice_at shardCode_ok (i := 383) (by kernel_rfl)

theorem code_384 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[384]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2139], srcs := [PTX.Opnd.reg 2125, PTX.Opnd.imm 140] } }) :=
  codeSlice_at shardCode_ok (i := 384) (by kernel_rfl)

theorem code_385 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[385]? = some (
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 2140], srcs := [PTX.Opnd.reg 2125, PTX.Opnd.imm 142] } }) :=
  codeSlice_at shardCode_ok (i := 385) (by kernel_rfl)

theorem code_386 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[386]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 16, dsts := [some 199],
          srcs := [PTX.Opnd.imm 0] } }) :=
  codeSlice_at shardCode_ok (i := 386) (by kernel_rfl)

theorem code_387 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[387]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 198],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 387) (by kernel_rfl)

theorem code_388 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[388]? = some (
    { guard := some (81, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2077 64, off := 0 }, dsts := [some 198], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 388) (by kernel_rfl)

theorem code_389 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[389]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 200],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 389) (by kernel_rfl)

theorem code_390 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[390]? = some (
    { guard := some (81, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2078 64, off := 0 }, dsts := [some 200], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 390) (by kernel_rfl)

theorem code_391 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[391]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 201],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 391) (by kernel_rfl)

theorem code_392 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[392]? = some (
    { guard := some (81, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2079 64, off := 0 }, dsts := [some 201], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 392) (by kernel_rfl)

theorem code_393 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[393]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 202],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 393) (by kernel_rfl)

theorem code_394 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[394]? = some (
    { guard := some (81, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2080 64, off := 0 }, dsts := [some 202], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 394) (by kernel_rfl)

theorem code_395 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[395]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 203],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 395) (by kernel_rfl)

theorem code_396 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[396]? = some (
    { guard := some (81, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2081 64, off := 0 }, dsts := [some 203], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 396) (by kernel_rfl)

theorem code_397 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[397]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 204],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 397) (by kernel_rfl)

theorem code_398 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[398]? = some (
    { guard := some (81, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2082 64, off := 0 }, dsts := [some 204], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 398) (by kernel_rfl)

theorem code_399 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[399]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 205],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 399) (by kernel_rfl)

theorem code_400 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[400]? = some (
    { guard := some (81, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2083 64, off := 0 }, dsts := [some 205], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 400) (by kernel_rfl)

theorem code_401 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[401]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 206],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 401) (by kernel_rfl)

theorem code_402 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[402]? = some (
    { guard := some (81, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2084 64, off := 0 }, dsts := [some 206], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 402) (by kernel_rfl)

theorem code_403 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[403]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 207],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 403) (by kernel_rfl)

theorem code_404 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[404]? = some (
    { guard := some (81, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2085 64, off := 0 }, dsts := [some 207], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 404) (by kernel_rfl)

theorem code_405 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[405]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 208],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 405) (by kernel_rfl)

theorem code_406 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[406]? = some (
    { guard := some (81, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2086 64, off := 0 }, dsts := [some 208], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 406) (by kernel_rfl)

theorem code_407 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[407]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 209],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 407) (by kernel_rfl)

theorem code_408 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[408]? = some (
    { guard := some (81, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2087 64, off := 0 }, dsts := [some 209], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 408) (by kernel_rfl)

theorem code_409 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[409]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 210],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 409) (by kernel_rfl)

theorem code_410 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[410]? = some (
    { guard := some (81, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2088 64, off := 0 }, dsts := [some 210], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 410) (by kernel_rfl)

theorem code_411 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[411]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 211],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 411) (by kernel_rfl)

theorem code_412 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[412]? = some (
    { guard := some (81, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2089 64, off := 0 }, dsts := [some 211], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 412) (by kernel_rfl)

theorem code_413 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[413]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 212],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 413) (by kernel_rfl)

theorem code_414 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[414]? = some (
    { guard := some (81, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2090 64, off := 0 }, dsts := [some 212], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 414) (by kernel_rfl)

theorem code_415 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[415]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 213],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 415) (by kernel_rfl)

theorem code_416 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[416]? = some (
    { guard := some (81, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2091 64, off := 0 }, dsts := [some 213], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 416) (by kernel_rfl)

theorem code_417 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[417]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 214],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 417) (by kernel_rfl)

theorem code_418 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[418]? = some (
    { guard := some (81, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2092 64, off := 0 }, dsts := [some 214], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 418) (by kernel_rfl)

theorem code_419 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[419]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 215],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 419) (by kernel_rfl)

theorem code_420 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[420]? = some (
    { guard := some (82, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2093 64, off := 0 }, dsts := [some 215], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 420) (by kernel_rfl)

theorem code_421 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[421]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 216],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 421) (by kernel_rfl)

theorem code_422 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[422]? = some (
    { guard := some (82, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2094 64, off := 0 }, dsts := [some 216], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 422) (by kernel_rfl)

theorem code_423 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[423]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 217],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 423) (by kernel_rfl)

theorem code_424 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[424]? = some (
    { guard := some (82, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2095 64, off := 0 }, dsts := [some 217], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 424) (by kernel_rfl)

theorem code_425 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[425]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 218],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 425) (by kernel_rfl)

theorem code_426 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[426]? = some (
    { guard := some (82, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2096 64, off := 0 }, dsts := [some 218], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 426) (by kernel_rfl)

theorem code_427 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[427]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 219],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 427) (by kernel_rfl)

theorem code_428 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[428]? = some (
    { guard := some (82, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2097 64, off := 0 }, dsts := [some 219], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 428) (by kernel_rfl)

theorem code_429 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[429]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 220],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 429) (by kernel_rfl)

theorem code_430 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[430]? = some (
    { guard := some (82, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2098 64, off := 0 }, dsts := [some 220], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 430) (by kernel_rfl)

theorem code_431 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[431]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 221],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 431) (by kernel_rfl)

theorem code_432 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[432]? = some (
    { guard := some (82, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2099 64, off := 0 }, dsts := [some 221], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 432) (by kernel_rfl)

theorem code_433 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[433]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 222],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 433) (by kernel_rfl)

theorem code_434 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[434]? = some (
    { guard := some (82, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2100 64, off := 0 }, dsts := [some 222], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 434) (by kernel_rfl)

theorem code_435 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[435]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 223],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 435) (by kernel_rfl)

theorem code_436 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[436]? = some (
    { guard := some (82, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2101 64, off := 0 }, dsts := [some 223], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 436) (by kernel_rfl)

theorem code_437 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[437]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 224],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 437) (by kernel_rfl)

theorem code_438 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[438]? = some (
    { guard := some (82, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2102 64, off := 0 }, dsts := [some 224], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 438) (by kernel_rfl)

theorem code_439 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[439]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 225],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 439) (by kernel_rfl)

theorem code_440 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[440]? = some (
    { guard := some (82, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2103 64, off := 0 }, dsts := [some 225], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 440) (by kernel_rfl)

theorem code_441 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[441]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 226],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 441) (by kernel_rfl)

theorem code_442 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[442]? = some (
    { guard := some (82, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2104 64, off := 0 }, dsts := [some 226], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 442) (by kernel_rfl)

theorem code_443 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[443]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 227],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 443) (by kernel_rfl)

theorem code_444 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[444]? = some (
    { guard := some (82, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2105 64, off := 0 }, dsts := [some 227], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 444) (by kernel_rfl)

theorem code_445 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[445]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 228],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 445) (by kernel_rfl)

theorem code_446 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[446]? = some (
    { guard := some (82, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2106 64, off := 0 }, dsts := [some 228], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 446) (by kernel_rfl)

theorem code_447 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[447]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 229],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 447) (by kernel_rfl)

theorem code_448 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[448]? = some (
    { guard := some (82, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2107 64, off := 0 }, dsts := [some 229], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 448) (by kernel_rfl)

theorem code_449 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[449]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 230],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 449) (by kernel_rfl)

theorem code_450 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[450]? = some (
    { guard := some (82, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2108 64, off := 0 }, dsts := [some 230], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 450) (by kernel_rfl)

theorem code_451 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[451]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 231],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 451) (by kernel_rfl)

theorem code_452 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[452]? = some (
    { guard := some (83, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2109 64, off := 0 }, dsts := [some 231], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 452) (by kernel_rfl)

theorem code_453 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[453]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 232],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 453) (by kernel_rfl)

theorem code_454 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[454]? = some (
    { guard := some (83, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2110 64, off := 0 }, dsts := [some 232], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 454) (by kernel_rfl)

theorem code_455 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[455]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 233],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 455) (by kernel_rfl)

theorem code_456 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[456]? = some (
    { guard := some (83, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2111 64, off := 0 }, dsts := [some 233], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 456) (by kernel_rfl)

theorem code_457 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[457]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 234],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 457) (by kernel_rfl)

theorem code_458 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[458]? = some (
    { guard := some (83, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2112 64, off := 0 }, dsts := [some 234], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 458) (by kernel_rfl)

theorem code_459 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[459]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 235],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 459) (by kernel_rfl)

theorem code_460 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[460]? = some (
    { guard := some (83, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2113 64, off := 0 }, dsts := [some 235], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 460) (by kernel_rfl)

theorem code_461 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[461]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 236],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 461) (by kernel_rfl)

theorem code_462 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[462]? = some (
    { guard := some (83, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2114 64, off := 0 }, dsts := [some 236], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 462) (by kernel_rfl)

theorem code_463 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[463]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 237],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 463) (by kernel_rfl)

theorem code_464 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[464]? = some (
    { guard := some (83, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2115 64, off := 0 }, dsts := [some 237], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 464) (by kernel_rfl)

theorem code_465 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[465]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 238],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 465) (by kernel_rfl)

theorem code_466 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[466]? = some (
    { guard := some (83, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2116 64, off := 0 }, dsts := [some 238], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 466) (by kernel_rfl)

theorem code_467 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[467]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 239],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 467) (by kernel_rfl)

theorem code_468 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[468]? = some (
    { guard := some (83, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2117 64, off := 0 }, dsts := [some 239], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 468) (by kernel_rfl)

theorem code_469 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[469]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 240],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 469) (by kernel_rfl)

theorem code_470 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[470]? = some (
    { guard := some (83, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2118 64, off := 0 }, dsts := [some 240], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 470) (by kernel_rfl)

theorem code_471 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[471]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 241],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 471) (by kernel_rfl)

theorem code_472 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[472]? = some (
    { guard := some (83, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2119 64, off := 0 }, dsts := [some 241], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 472) (by kernel_rfl)

theorem code_473 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[473]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 242],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 473) (by kernel_rfl)

theorem code_474 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[474]? = some (
    { guard := some (83, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2120 64, off := 0 }, dsts := [some 242], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 474) (by kernel_rfl)

theorem code_475 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[475]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 243],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 475) (by kernel_rfl)

theorem code_476 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[476]? = some (
    { guard := some (83, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2121 64, off := 0 }, dsts := [some 243], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 476) (by kernel_rfl)

theorem code_477 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[477]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 244],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 477) (by kernel_rfl)

theorem code_478 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[478]? = some (
    { guard := some (83, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2122 64, off := 0 }, dsts := [some 244], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 478) (by kernel_rfl)

theorem code_479 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[479]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 245],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 479) (by kernel_rfl)

theorem code_480 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[480]? = some (
    { guard := some (83, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2123 64, off := 0 }, dsts := [some 245], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 480) (by kernel_rfl)

theorem code_481 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[481]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 246],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 481) (by kernel_rfl)

theorem code_482 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[482]? = some (
    { guard := some (83, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2124 64, off := 0 }, dsts := [some 246], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 482) (by kernel_rfl)

theorem code_483 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[483]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 247],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 483) (by kernel_rfl)

theorem code_484 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[484]? = some (
    { guard := some (84, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2125 64, off := 0 }, dsts := [some 247], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 484) (by kernel_rfl)

theorem code_485 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[485]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 248],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 485) (by kernel_rfl)

theorem code_486 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[486]? = some (
    { guard := some (84, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2126 64, off := 0 }, dsts := [some 248], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 486) (by kernel_rfl)

theorem code_487 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[487]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 249],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 487) (by kernel_rfl)

theorem code_488 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[488]? = some (
    { guard := some (84, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2127 64, off := 0 }, dsts := [some 249], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 488) (by kernel_rfl)

theorem code_489 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[489]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 250],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 489) (by kernel_rfl)

theorem code_490 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[490]? = some (
    { guard := some (84, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2128 64, off := 0 }, dsts := [some 250], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 490) (by kernel_rfl)

theorem code_491 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[491]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 251],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 491) (by kernel_rfl)

theorem code_492 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[492]? = some (
    { guard := some (84, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2129 64, off := 0 }, dsts := [some 251], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 492) (by kernel_rfl)

theorem code_493 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[493]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 252],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 493) (by kernel_rfl)

theorem code_494 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[494]? = some (
    { guard := some (84, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2130 64, off := 0 }, dsts := [some 252], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 494) (by kernel_rfl)

theorem code_495 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[495]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 253],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 495) (by kernel_rfl)

theorem code_496 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[496]? = some (
    { guard := some (84, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2131 64, off := 0 }, dsts := [some 253], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 496) (by kernel_rfl)

theorem code_497 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[497]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 254],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 497) (by kernel_rfl)

theorem code_498 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[498]? = some (
    { guard := some (84, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2132 64, off := 0 }, dsts := [some 254], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 498) (by kernel_rfl)

theorem code_499 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[499]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 255],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 499) (by kernel_rfl)

theorem code_500 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[500]? = some (
    { guard := some (84, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2133 64, off := 0 }, dsts := [some 255], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 500) (by kernel_rfl)

theorem code_501 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[501]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 256],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 501) (by kernel_rfl)

theorem code_502 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[502]? = some (
    { guard := some (84, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2134 64, off := 0 }, dsts := [some 256], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 502) (by kernel_rfl)

theorem code_503 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[503]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 257],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 503) (by kernel_rfl)

theorem code_504 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[504]? = some (
    { guard := some (84, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2135 64, off := 0 }, dsts := [some 257], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 504) (by kernel_rfl)

theorem code_505 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[505]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 258],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 505) (by kernel_rfl)

theorem code_506 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[506]? = some (
    { guard := some (84, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2136 64, off := 0 }, dsts := [some 258], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 506) (by kernel_rfl)

theorem code_507 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[507]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 259],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 507) (by kernel_rfl)

theorem code_508 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[508]? = some (
    { guard := some (84, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2137 64, off := 0 }, dsts := [some 259], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 508) (by kernel_rfl)

theorem code_509 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[509]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 260],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 509) (by kernel_rfl)

theorem code_510 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[510]? = some (
    { guard := some (84, false),
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 16, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2138 64, off := 0 }, dsts := [some 260], srcs := [],
          mmio := false } }) :=
  codeSlice_at shardCode_ok (i := 510) (by kernel_rfl)

theorem code_511 : PTX.Kernels.InklingRelDecode.Decoded.kernel.code[511]? = some (
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 16, dsts := [some 261],
          srcs := [PTX.Opnd.reg 199] } }) :=
  codeSlice_at shardCode_ok (i := 511) (by kernel_rfl)

end PTX.Kernels.InklingRelDecode.Flow

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Cert.Shard1

@[expose] public section

set_option linter.style.longLine false

namespace PTX.Kernels.TmlFa4Fwd.Flow
open PTX PTX.V5.Cert PTX.Kernels.TmlFa4Fwd.Proof.Shard1

theorem code_512 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[512]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7172],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 0) rfl

theorem code_513 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[513]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 772],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 1) rfl

theorem code_514 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[514]? = some
    { guard := some (4, false), op := PTX.Op.bra 488 false } :=
  codeSlice_at shardCode_ok (i := 2) rfl

theorem code_515 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[515]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1848], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 56] } } :=
  codeSlice_at shardCode_ok (i := 3) rfl

theorem code_516 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[516]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1849],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 4) rfl

theorem code_517 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[517]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9606 1848 0 (PTX.Opnd.reg 1849) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 5) rfl

theorem code_518 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[518]? = some
    { guard := some (9606, false), op := PTX.Op.bra 520 true } :=
  codeSlice_at shardCode_ok (i := 6) rfl

theorem code_519 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[519]? = some
    { guard := none, op := PTX.Op.bra 517 true } :=
  codeSlice_at shardCode_ok (i := 7) rfl

theorem code_520 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[520]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9535],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 8) rfl

theorem code_521 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[521]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 773],
          srcs := [PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 9) rfl

theorem code_522 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[522]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 5],
          srcs := [PTX.Opnd.reg 773] } } :=
  codeSlice_at shardCode_ok (i := 10) rfl

theorem code_523 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[523]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7535], srcs := [PTX.Opnd.reg 9535, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 11) rfl

theorem code_524 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[524]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7536], srcs := [PTX.Opnd.reg 7295, PTX.Opnd.reg 7535] } } :=
  codeSlice_at shardCode_ok (i := 12) rfl

theorem code_525 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[525]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.s) 32, vec := 1,
          ext := PTX.MemExt.sign 64, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7536 64, off := 0 }, dsts := [some 7537], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 13) rfl

theorem code_526 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[526]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7538], srcs := [PTX.Opnd.reg 7294, PTX.Opnd.reg 7535] } } :=
  codeSlice_at shardCode_ok (i := 14) rfl

theorem code_527 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[527]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.s) 32, vec := 1,
          ext := PTX.MemExt.sign 64, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7538 64, off := 0 }, dsts := [some 7539], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 15) rfl

theorem code_528 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[528]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7540], srcs := [PTX.Opnd.reg 7495, PTX.Opnd.reg 7537] } } :=
  codeSlice_at shardCode_ok (i := 16) rfl

theorem code_529 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[529]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7541],
          srcs := [PTX.Opnd.reg 7493, PTX.Opnd.reg 7539, PTX.Opnd.reg 7540] } } :=
  codeSlice_at shardCode_ok (i := 17) rfl

theorem code_530 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[530]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7542], srcs := [PTX.Opnd.reg 7541, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 18) rfl

theorem code_531 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[531]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7543], srcs := [PTX.Opnd.reg 7300, PTX.Opnd.reg 7542] } } :=
  codeSlice_at shardCode_ok (i := 19) rfl

theorem code_532 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[532]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7544], srcs := [PTX.Opnd.reg 9535, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 20) rfl

theorem code_533 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[533]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7545], srcs := [PTX.Opnd.reg 7292, PTX.Opnd.reg 7544] } } :=
  codeSlice_at shardCode_ok (i := 21) rfl

theorem code_534 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[534]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7545 64, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 7543], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 22) rfl

theorem code_535 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[535]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9535],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 23) rfl

theorem code_536 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[536]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 773],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 24) rfl

theorem code_537 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[537]? = some
    { guard := some (5, false), op := PTX.Op.bra 522 false } :=
  codeSlice_at shardCode_ok (i := 25) rfl

theorem code_538 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[538]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 123], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 14] } } :=
  codeSlice_at shardCode_ok (i := 26) rfl

theorem code_539 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[539]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1850], srcs := [PTX.Opnd.reg 1081, PTX.Opnd.reg 1092] } } :=
  codeSlice_at shardCode_ok (i := 27) rfl

theorem code_540 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[540]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1851], srcs := [PTX.Opnd.reg 1086, PTX.Opnd.reg 1850] } } :=
  codeSlice_at shardCode_ok (i := 28) rfl

theorem code_541 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[541]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1852],
          srcs := [PTX.Opnd.reg 1851, PTX.Opnd.imm 0, PTX.Opnd.reg 121] } } :=
  codeSlice_at shardCode_ok (i := 29) rfl

theorem code_542 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[542]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 124], srcs := [PTX.Opnd.reg 1852, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 30) rfl

theorem code_543 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[543]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 2, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7292 64, off := 0 }, dsts := [some 1853, some 1854],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 31) rfl

theorem code_544 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[544]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1855], srcs := [PTX.Opnd.reg 1853, PTX.Opnd.imm 0, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 32) rfl

theorem code_545 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[545]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1856], srcs := [PTX.Opnd.reg 1854, PTX.Opnd.imm 0, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 33) rfl

theorem code_546 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[546]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7546],
          srcs := [PTX.Opnd.reg 1855, PTX.Opnd.reg 1856] } } :=
  codeSlice_at shardCode_ok (i := 34) rfl

theorem code_547 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[547]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 7547], srcs := [PTX.Opnd.reg 1082, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 35) rfl

theorem code_548 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[548]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7548], srcs := [PTX.Opnd.reg 7546, PTX.Opnd.reg 7547] } } :=
  codeSlice_at shardCode_ok (i := 36) rfl

theorem code_549 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[549]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1098],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 124] } } :=
  codeSlice_at shardCode_ok (i := 37) rfl

theorem code_550 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[550]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 0 7548 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1098))
        none } :=
  codeSlice_at shardCode_ok (i := 38) rfl

theorem code_551 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[551]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 16384 7548 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1098))
        none } :=
  codeSlice_at shardCode_ok (i := 39) rfl

theorem code_552 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[552]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 125], srcs := [PTX.Opnd.reg 1852, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 40) rfl

theorem code_553 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[553]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1857], srcs := [PTX.Opnd.reg 1853, PTX.Opnd.imm 1, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 41) rfl

theorem code_554 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[554]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1858], srcs := [PTX.Opnd.reg 1854, PTX.Opnd.imm 1, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 42) rfl

theorem code_555 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[555]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7549],
          srcs := [PTX.Opnd.reg 1857, PTX.Opnd.reg 1858] } } :=
  codeSlice_at shardCode_ok (i := 43) rfl

theorem code_556 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[556]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7550], srcs := [PTX.Opnd.reg 7549, PTX.Opnd.reg 7547] } } :=
  codeSlice_at shardCode_ok (i := 44) rfl

theorem code_557 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[557]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1099],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 125] } } :=
  codeSlice_at shardCode_ok (i := 45) rfl

theorem code_558 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[558]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 0 7550 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1099))
        none } :=
  codeSlice_at shardCode_ok (i := 46) rfl

theorem code_559 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[559]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 16384 7550 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1099))
        none } :=
  codeSlice_at shardCode_ok (i := 47) rfl

theorem code_560 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[560]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 126], srcs := [PTX.Opnd.reg 1852, PTX.Opnd.imm 16] } } :=
  codeSlice_at shardCode_ok (i := 48) rfl

theorem code_561 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[561]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1859], srcs := [PTX.Opnd.reg 1853, PTX.Opnd.imm 2, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 49) rfl

theorem code_562 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[562]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1860], srcs := [PTX.Opnd.reg 1854, PTX.Opnd.imm 2, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 50) rfl

theorem code_563 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[563]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7551],
          srcs := [PTX.Opnd.reg 1859, PTX.Opnd.reg 1860] } } :=
  codeSlice_at shardCode_ok (i := 51) rfl

theorem code_564 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[564]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7552], srcs := [PTX.Opnd.reg 7551, PTX.Opnd.reg 7547] } } :=
  codeSlice_at shardCode_ok (i := 52) rfl

theorem code_565 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[565]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1100],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 126] } } :=
  codeSlice_at shardCode_ok (i := 53) rfl

theorem code_566 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[566]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 2048 7552 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1100))
        none } :=
  codeSlice_at shardCode_ok (i := 54) rfl

theorem code_567 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[567]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 18432 7552 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1100))
        none } :=
  codeSlice_at shardCode_ok (i := 55) rfl

theorem code_568 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[568]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 127], srcs := [PTX.Opnd.reg 1852, PTX.Opnd.imm 24] } } :=
  codeSlice_at shardCode_ok (i := 56) rfl

theorem code_569 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[569]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1861], srcs := [PTX.Opnd.reg 1853, PTX.Opnd.imm 3, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 57) rfl

theorem code_570 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[570]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1862], srcs := [PTX.Opnd.reg 1854, PTX.Opnd.imm 3, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 58) rfl

theorem code_571 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[571]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7553],
          srcs := [PTX.Opnd.reg 1861, PTX.Opnd.reg 1862] } } :=
  codeSlice_at shardCode_ok (i := 59) rfl

theorem code_572 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[572]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7554], srcs := [PTX.Opnd.reg 7553, PTX.Opnd.reg 7547] } } :=
  codeSlice_at shardCode_ok (i := 60) rfl

theorem code_573 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[573]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1101],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 127] } } :=
  codeSlice_at shardCode_ok (i := 61) rfl

theorem code_574 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[574]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 2048 7554 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1101))
        none } :=
  codeSlice_at shardCode_ok (i := 62) rfl

theorem code_575 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[575]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 18432 7554 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1101))
        none } :=
  codeSlice_at shardCode_ok (i := 63) rfl

theorem code_576 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[576]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 128], srcs := [PTX.Opnd.reg 1852, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 64) rfl

theorem code_577 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[577]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1863], srcs := [PTX.Opnd.reg 1853, PTX.Opnd.imm 4, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 65) rfl

theorem code_578 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[578]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1864], srcs := [PTX.Opnd.reg 1854, PTX.Opnd.imm 4, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 66) rfl

theorem code_579 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[579]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7555],
          srcs := [PTX.Opnd.reg 1863, PTX.Opnd.reg 1864] } } :=
  codeSlice_at shardCode_ok (i := 67) rfl

theorem code_580 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[580]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7556], srcs := [PTX.Opnd.reg 7555, PTX.Opnd.reg 7547] } } :=
  codeSlice_at shardCode_ok (i := 68) rfl

theorem code_581 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[581]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1102],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 128] } } :=
  codeSlice_at shardCode_ok (i := 69) rfl

theorem code_582 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[582]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 4096 7556 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1102))
        none } :=
  codeSlice_at shardCode_ok (i := 70) rfl

theorem code_583 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[583]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 20480 7556 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1102))
        none } :=
  codeSlice_at shardCode_ok (i := 71) rfl

theorem code_584 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[584]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 129], srcs := [PTX.Opnd.reg 1852, PTX.Opnd.imm 40] } } :=
  codeSlice_at shardCode_ok (i := 72) rfl

theorem code_585 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[585]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1865], srcs := [PTX.Opnd.reg 1853, PTX.Opnd.imm 5, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 73) rfl

theorem code_586 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[586]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1866], srcs := [PTX.Opnd.reg 1854, PTX.Opnd.imm 5, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 74) rfl

theorem code_587 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[587]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7557],
          srcs := [PTX.Opnd.reg 1865, PTX.Opnd.reg 1866] } } :=
  codeSlice_at shardCode_ok (i := 75) rfl

theorem code_588 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[588]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7558], srcs := [PTX.Opnd.reg 7557, PTX.Opnd.reg 7547] } } :=
  codeSlice_at shardCode_ok (i := 76) rfl

theorem code_589 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[589]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1103],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 129] } } :=
  codeSlice_at shardCode_ok (i := 77) rfl

theorem code_590 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[590]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 4096 7558 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1103))
        none } :=
  codeSlice_at shardCode_ok (i := 78) rfl

theorem code_591 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[591]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 20480 7558 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1103))
        none } :=
  codeSlice_at shardCode_ok (i := 79) rfl

theorem code_592 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[592]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 130], srcs := [PTX.Opnd.reg 1852, PTX.Opnd.imm 48] } } :=
  codeSlice_at shardCode_ok (i := 80) rfl

theorem code_593 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[593]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1867], srcs := [PTX.Opnd.reg 1853, PTX.Opnd.imm 6, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 81) rfl

theorem code_594 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[594]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1868], srcs := [PTX.Opnd.reg 1854, PTX.Opnd.imm 6, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 82) rfl

theorem code_595 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[595]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7559],
          srcs := [PTX.Opnd.reg 1867, PTX.Opnd.reg 1868] } } :=
  codeSlice_at shardCode_ok (i := 83) rfl

theorem code_596 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[596]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7560], srcs := [PTX.Opnd.reg 7559, PTX.Opnd.reg 7547] } } :=
  codeSlice_at shardCode_ok (i := 84) rfl

theorem code_597 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[597]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1104],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 130] } } :=
  codeSlice_at shardCode_ok (i := 85) rfl

theorem code_598 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[598]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 6144 7560 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1104))
        none } :=
  codeSlice_at shardCode_ok (i := 86) rfl

theorem code_599 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[599]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 22528 7560 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1104))
        none } :=
  codeSlice_at shardCode_ok (i := 87) rfl

theorem code_600 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[600]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 131], srcs := [PTX.Opnd.reg 1852, PTX.Opnd.imm 56] } } :=
  codeSlice_at shardCode_ok (i := 88) rfl

theorem code_601 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[601]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1869], srcs := [PTX.Opnd.reg 1853, PTX.Opnd.imm 7, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 89) rfl

theorem code_602 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[602]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1870], srcs := [PTX.Opnd.reg 1854, PTX.Opnd.imm 7, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 90) rfl

theorem code_603 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[603]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7561],
          srcs := [PTX.Opnd.reg 1869, PTX.Opnd.reg 1870] } } :=
  codeSlice_at shardCode_ok (i := 91) rfl

theorem code_604 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[604]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7562], srcs := [PTX.Opnd.reg 7561, PTX.Opnd.reg 7547] } } :=
  codeSlice_at shardCode_ok (i := 92) rfl

theorem code_605 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[605]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1105],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 131] } } :=
  codeSlice_at shardCode_ok (i := 93) rfl

theorem code_606 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[606]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 6144 7562 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1105))
        none } :=
  codeSlice_at shardCode_ok (i := 94) rfl

theorem code_607 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[607]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 22528 7562 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1105))
        none } :=
  codeSlice_at shardCode_ok (i := 95) rfl

theorem code_608 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[608]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 132], srcs := [PTX.Opnd.reg 1852, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 96) rfl

theorem code_609 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[609]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 2, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7292 64, off := 8 }, dsts := [some 1871, some 1872],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 97) rfl

theorem code_610 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[610]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1873], srcs := [PTX.Opnd.reg 1871, PTX.Opnd.imm 0, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 98) rfl

theorem code_611 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[611]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1874], srcs := [PTX.Opnd.reg 1872, PTX.Opnd.imm 0, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 99) rfl

theorem code_612 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[612]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7563],
          srcs := [PTX.Opnd.reg 1873, PTX.Opnd.reg 1874] } } :=
  codeSlice_at shardCode_ok (i := 100) rfl

theorem code_613 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[613]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7564], srcs := [PTX.Opnd.reg 7563, PTX.Opnd.reg 7547] } } :=
  codeSlice_at shardCode_ok (i := 101) rfl

theorem code_614 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[614]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1106],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 132] } } :=
  codeSlice_at shardCode_ok (i := 102) rfl

theorem code_615 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[615]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 8192 7564 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1106))
        none } :=
  codeSlice_at shardCode_ok (i := 103) rfl

theorem code_616 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[616]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 24576 7564 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1106))
        none } :=
  codeSlice_at shardCode_ok (i := 104) rfl

theorem code_617 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[617]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 133], srcs := [PTX.Opnd.reg 1852, PTX.Opnd.imm 72] } } :=
  codeSlice_at shardCode_ok (i := 105) rfl

theorem code_618 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[618]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1875], srcs := [PTX.Opnd.reg 1871, PTX.Opnd.imm 1, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 106) rfl

theorem code_619 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[619]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1876], srcs := [PTX.Opnd.reg 1872, PTX.Opnd.imm 1, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 107) rfl

theorem code_620 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[620]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7565],
          srcs := [PTX.Opnd.reg 1875, PTX.Opnd.reg 1876] } } :=
  codeSlice_at shardCode_ok (i := 108) rfl

theorem code_621 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[621]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7566], srcs := [PTX.Opnd.reg 7565, PTX.Opnd.reg 7547] } } :=
  codeSlice_at shardCode_ok (i := 109) rfl

theorem code_622 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[622]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1107],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 133] } } :=
  codeSlice_at shardCode_ok (i := 110) rfl

theorem code_623 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[623]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 8192 7566 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1107))
        none } :=
  codeSlice_at shardCode_ok (i := 111) rfl

theorem code_624 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[624]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 24576 7566 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1107))
        none } :=
  codeSlice_at shardCode_ok (i := 112) rfl

theorem code_625 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[625]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 134], srcs := [PTX.Opnd.reg 1852, PTX.Opnd.imm 80] } } :=
  codeSlice_at shardCode_ok (i := 113) rfl

theorem code_626 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[626]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1877], srcs := [PTX.Opnd.reg 1871, PTX.Opnd.imm 2, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 114) rfl

theorem code_627 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[627]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1878], srcs := [PTX.Opnd.reg 1872, PTX.Opnd.imm 2, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 115) rfl

theorem code_628 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[628]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7567],
          srcs := [PTX.Opnd.reg 1877, PTX.Opnd.reg 1878] } } :=
  codeSlice_at shardCode_ok (i := 116) rfl

theorem code_629 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[629]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7568], srcs := [PTX.Opnd.reg 7567, PTX.Opnd.reg 7547] } } :=
  codeSlice_at shardCode_ok (i := 117) rfl

theorem code_630 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[630]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1108],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 134] } } :=
  codeSlice_at shardCode_ok (i := 118) rfl

theorem code_631 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[631]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 10240 7568 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1108))
        none } :=
  codeSlice_at shardCode_ok (i := 119) rfl

theorem code_632 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[632]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 26624 7568 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1108))
        none } :=
  codeSlice_at shardCode_ok (i := 120) rfl

theorem code_633 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[633]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 135], srcs := [PTX.Opnd.reg 1852, PTX.Opnd.imm 88] } } :=
  codeSlice_at shardCode_ok (i := 121) rfl

theorem code_634 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[634]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1879], srcs := [PTX.Opnd.reg 1871, PTX.Opnd.imm 3, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 122) rfl

theorem code_635 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[635]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1880], srcs := [PTX.Opnd.reg 1872, PTX.Opnd.imm 3, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 123) rfl

theorem code_636 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[636]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7569],
          srcs := [PTX.Opnd.reg 1879, PTX.Opnd.reg 1880] } } :=
  codeSlice_at shardCode_ok (i := 124) rfl

theorem code_637 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[637]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7570], srcs := [PTX.Opnd.reg 7569, PTX.Opnd.reg 7547] } } :=
  codeSlice_at shardCode_ok (i := 125) rfl

theorem code_638 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[638]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1109],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 135] } } :=
  codeSlice_at shardCode_ok (i := 126) rfl

theorem code_639 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[639]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 10240 7570 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1109))
        none } :=
  codeSlice_at shardCode_ok (i := 127) rfl

theorem code_640 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[640]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 26624 7570 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1109))
        none } :=
  codeSlice_at shardCode_ok (i := 128) rfl

theorem code_641 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[641]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 136], srcs := [PTX.Opnd.reg 1852, PTX.Opnd.imm 96] } } :=
  codeSlice_at shardCode_ok (i := 129) rfl

theorem code_642 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[642]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1881], srcs := [PTX.Opnd.reg 1871, PTX.Opnd.imm 4, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 130) rfl

theorem code_643 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[643]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1882], srcs := [PTX.Opnd.reg 1872, PTX.Opnd.imm 4, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 131) rfl

theorem code_644 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[644]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7571],
          srcs := [PTX.Opnd.reg 1881, PTX.Opnd.reg 1882] } } :=
  codeSlice_at shardCode_ok (i := 132) rfl

theorem code_645 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[645]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7572], srcs := [PTX.Opnd.reg 7571, PTX.Opnd.reg 7547] } } :=
  codeSlice_at shardCode_ok (i := 133) rfl

theorem code_646 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[646]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1110],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 136] } } :=
  codeSlice_at shardCode_ok (i := 134) rfl

theorem code_647 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[647]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 12288 7572 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1110))
        none } :=
  codeSlice_at shardCode_ok (i := 135) rfl

theorem code_648 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[648]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 28672 7572 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1110))
        none } :=
  codeSlice_at shardCode_ok (i := 136) rfl

theorem code_649 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[649]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 137],
          srcs := [PTX.Opnd.reg 1852, PTX.Opnd.imm 104] } } :=
  codeSlice_at shardCode_ok (i := 137) rfl

theorem code_650 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[650]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1883], srcs := [PTX.Opnd.reg 1871, PTX.Opnd.imm 5, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 138) rfl

theorem code_651 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[651]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1884], srcs := [PTX.Opnd.reg 1872, PTX.Opnd.imm 5, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 139) rfl

theorem code_652 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[652]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7573],
          srcs := [PTX.Opnd.reg 1883, PTX.Opnd.reg 1884] } } :=
  codeSlice_at shardCode_ok (i := 140) rfl

theorem code_653 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[653]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7574], srcs := [PTX.Opnd.reg 7573, PTX.Opnd.reg 7547] } } :=
  codeSlice_at shardCode_ok (i := 141) rfl

theorem code_654 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[654]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1111],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 137] } } :=
  codeSlice_at shardCode_ok (i := 142) rfl

theorem code_655 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[655]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 12288 7574 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1111))
        none } :=
  codeSlice_at shardCode_ok (i := 143) rfl

theorem code_656 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[656]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 28672 7574 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1111))
        none } :=
  codeSlice_at shardCode_ok (i := 144) rfl

theorem code_657 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[657]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 138],
          srcs := [PTX.Opnd.reg 1852, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 145) rfl

theorem code_658 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[658]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1885], srcs := [PTX.Opnd.reg 1871, PTX.Opnd.imm 6, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 146) rfl

theorem code_659 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[659]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1886], srcs := [PTX.Opnd.reg 1872, PTX.Opnd.imm 6, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 147) rfl

theorem code_660 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[660]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7575],
          srcs := [PTX.Opnd.reg 1885, PTX.Opnd.reg 1886] } } :=
  codeSlice_at shardCode_ok (i := 148) rfl

theorem code_661 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[661]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7576], srcs := [PTX.Opnd.reg 7575, PTX.Opnd.reg 7547] } } :=
  codeSlice_at shardCode_ok (i := 149) rfl

theorem code_662 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[662]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1112],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 138] } } :=
  codeSlice_at shardCode_ok (i := 150) rfl

theorem code_663 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[663]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 14336 7576 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1112))
        none } :=
  codeSlice_at shardCode_ok (i := 151) rfl

theorem code_664 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[664]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 30720 7576 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1112))
        none } :=
  codeSlice_at shardCode_ok (i := 152) rfl

theorem code_665 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[665]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 139],
          srcs := [PTX.Opnd.reg 1852, PTX.Opnd.imm 120] } } :=
  codeSlice_at shardCode_ok (i := 153) rfl

theorem code_666 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[666]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1887], srcs := [PTX.Opnd.reg 1871, PTX.Opnd.imm 7, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 154) rfl

theorem code_667 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[667]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1888], srcs := [PTX.Opnd.reg 1872, PTX.Opnd.imm 7, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 155) rfl

theorem code_668 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[668]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7577],
          srcs := [PTX.Opnd.reg 1887, PTX.Opnd.reg 1888] } } :=
  codeSlice_at shardCode_ok (i := 156) rfl

theorem code_669 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[669]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7578], srcs := [PTX.Opnd.reg 7577, PTX.Opnd.reg 7547] } } :=
  codeSlice_at shardCode_ok (i := 157) rfl

theorem code_670 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[670]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1113],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 139] } } :=
  codeSlice_at shardCode_ok (i := 158) rfl

theorem code_671 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[671]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 14336 7578 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1113))
        none } :=
  codeSlice_at shardCode_ok (i := 159) rfl

theorem code_672 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[672]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 30720 7578 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1113))
        none } :=
  codeSlice_at shardCode_ok (i := 160) rfl

theorem code_673 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[673]? = some
    { guard := none, op := PTX.Op.cpAsyncCommit } :=
  codeSlice_at shardCode_ok (i := 161) rfl

theorem code_674 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[674]? = some
    { guard := none, op := PTX.Op.cpAsyncArrive true 2535 32 false } :=
  codeSlice_at shardCode_ok (i := 162) rfl

theorem code_675 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[675]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7177],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 163) rfl

theorem code_676 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[676]? = some
    { guard := some (123, false), op := PTX.Op.bra 780 false } :=
  codeSlice_at shardCode_ok (i := 164) rfl

theorem code_677 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[677]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1889], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 16] } } :=
  codeSlice_at shardCode_ok (i := 165) rfl

theorem code_678 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[678]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1890],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 166) rfl

theorem code_679 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[679]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9607 1889 0 (PTX.Opnd.reg 1890) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 167) rfl

theorem code_680 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[680]? = some
    { guard := some (9607, false), op := PTX.Op.bra 682 true } :=
  codeSlice_at shardCode_ok (i := 168) rfl

theorem code_681 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[681]? = some
    { guard := none, op := PTX.Op.bra 679 true } :=
  codeSlice_at shardCode_ok (i := 169) rfl

theorem code_682 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[682]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1891, some 140], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 170) rfl

theorem code_683 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[683]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 141],
          srcs := [PTX.Opnd.reg 140] } } :=
  codeSlice_at shardCode_ok (i := 171) rfl

theorem code_684 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[684]? = some
    { guard := some (141, false), op := PTX.Op.bra 687 false } :=
  codeSlice_at shardCode_ok (i := 172) rfl

theorem code_685 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[685]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1892],
          srcs := [PTX.Opnd.imm 32768] } } :=
  codeSlice_at shardCode_ok (i := 173) rfl

theorem code_686 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[686]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 2535 0 (PTX.Opnd.reg 1892) (PTX.Opnd.imm 1) false true
        (PTX.MbarScope.cta) (some 7579) } :=
  codeSlice_at shardCode_ok (i := 174) rfl

theorem code_687 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[687]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1893, some 142], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 175) rfl

theorem code_688 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[688]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 143],
          srcs := [PTX.Opnd.reg 142] } } :=
  codeSlice_at shardCode_ok (i := 176) rfl

theorem code_689 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[689]? = some
    { guard := some (143, false), op := PTX.Op.bra 694 false } :=
  codeSlice_at shardCode_ok (i := 177) rfl

theorem code_690 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[690]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 7580 (PTX.Opnd.reg 7291)) } :=
  codeSlice_at shardCode_ok (i := 178) rfl

theorem code_691 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[691]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7581],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 179) rfl

theorem code_692 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[692]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1894],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 180) rfl

theorem code_693 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[693]? = some
    { guard := none,
      op := PTX.Op.cpTensor false false 2535 3072 (PTX.Opnd.reg 7580) [PTX.Opnd.reg 1894,
          PTX.Opnd.reg 1087, PTX.Opnd.reg 7169] 2535 0 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 7581)) } :=
  codeSlice_at shardCode_ok (i := 181) rfl

theorem code_694 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[694]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1895, some 144], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 182) rfl

theorem code_695 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[695]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 145],
          srcs := [PTX.Opnd.reg 144] } } :=
  codeSlice_at shardCode_ok (i := 183) rfl

theorem code_696 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[696]? = some
    { guard := some (145, false), op := PTX.Op.bra 701 false } :=
  codeSlice_at shardCode_ok (i := 184) rfl

theorem code_697 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[697]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 7582 (PTX.Opnd.reg 7291)) } :=
  codeSlice_at shardCode_ok (i := 185) rfl

theorem code_698 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[698]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7583],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 186) rfl

theorem code_699 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[699]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1896],
          srcs := [PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 187) rfl

theorem code_700 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[700]? = some
    { guard := none,
      op := PTX.Op.cpTensor false false 2535 19456 (PTX.Opnd.reg 7582) [PTX.Opnd.reg 1896,
          PTX.Opnd.reg 1087, PTX.Opnd.reg 7169] 2535 0 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 7583)) } :=
  codeSlice_at shardCode_ok (i := 188) rfl

theorem code_701 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[701]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1114], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 320] } } :=
  codeSlice_at shardCode_ok (i := 189) rfl

theorem code_702 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[702]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1897], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 336] } } :=
  codeSlice_at shardCode_ok (i := 190) rfl

theorem code_703 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[703]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1898],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 191) rfl

theorem code_704 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[704]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9608 1897 0 (PTX.Opnd.reg 1898) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 192) rfl

theorem code_705 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[705]? = some
    { guard := some (9608, false), op := PTX.Op.bra 707 true } :=
  codeSlice_at shardCode_ok (i := 193) rfl

theorem code_706 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[706]? = some
    { guard := none, op := PTX.Op.bra 704 true } :=
  codeSlice_at shardCode_ok (i := 194) rfl

theorem code_707 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[707]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1899, some 146], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 195) rfl

theorem code_708 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[708]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 147],
          srcs := [PTX.Opnd.reg 146] } } :=
  codeSlice_at shardCode_ok (i := 196) rfl

theorem code_709 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[709]? = some
    { guard := some (147, false), op := PTX.Op.bra 712 false } :=
  codeSlice_at shardCode_ok (i := 197) rfl

theorem code_710 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[710]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1900],
          srcs := [PTX.Opnd.imm 32768] } } :=
  codeSlice_at shardCode_ok (i := 198) rfl

theorem code_711 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[711]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 1114 0 (PTX.Opnd.reg 1900) (PTX.Opnd.imm 1) false true
        (PTX.MbarScope.cta) (some 7584) } :=
  codeSlice_at shardCode_ok (i := 199) rfl

theorem code_712 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[712]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1901, some 148], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 200) rfl

theorem code_713 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[713]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 149],
          srcs := [PTX.Opnd.reg 148] } } :=
  codeSlice_at shardCode_ok (i := 201) rfl

theorem code_714 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[714]? = some
    { guard := some (149, false), op := PTX.Op.bra 720 false } :=
  codeSlice_at shardCode_ok (i := 202) rfl

theorem code_715 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[715]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1902], srcs := [PTX.Opnd.reg 1090, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 203) rfl

theorem code_716 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[716]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1903], srcs := [PTX.Opnd.imm 1152, PTX.Opnd.reg 1902] } } :=
  codeSlice_at shardCode_ok (i := 204) rfl

theorem code_717 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[717]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 7585 (PTX.Opnd.reg 7289)) } :=
  codeSlice_at shardCode_ok (i := 205) rfl

theorem code_718 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[718]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7586],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 206) rfl

theorem code_719 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[719]? = some
    { guard := none,
      op := PTX.Op.cpTensor false false 2535 166912 (PTX.Opnd.reg 7585) [PTX.Opnd.reg 1903,
          PTX.Opnd.reg 1087, PTX.Opnd.reg 7169] 1114 0 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 7586)) } :=
  codeSlice_at shardCode_ok (i := 207) rfl

theorem code_720 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[720]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1904, some 150], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 208) rfl

theorem code_721 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[721]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 151],
          srcs := [PTX.Opnd.reg 150] } } :=
  codeSlice_at shardCode_ok (i := 209) rfl

theorem code_722 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[722]? = some
    { guard := some (151, false), op := PTX.Op.bra 728 false } :=
  codeSlice_at shardCode_ok (i := 210) rfl

theorem code_723 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[723]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1905], srcs := [PTX.Opnd.reg 1090, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 211) rfl

theorem code_724 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[724]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1906], srcs := [PTX.Opnd.imm 1216, PTX.Opnd.reg 1905] } } :=
  codeSlice_at shardCode_ok (i := 212) rfl

theorem code_725 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[725]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 7587 (PTX.Opnd.reg 7289)) } :=
  codeSlice_at shardCode_ok (i := 213) rfl

theorem code_726 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[726]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7588],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 214) rfl

theorem code_727 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[727]? = some
    { guard := none,
      op := PTX.Op.cpTensor false false 2535 183296 (PTX.Opnd.reg 7587) [PTX.Opnd.reg 1906,
          PTX.Opnd.reg 1087, PTX.Opnd.reg 7169] 1114 0 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 7588)) } :=
  codeSlice_at shardCode_ok (i := 215) rfl

theorem code_728 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[728]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1907], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 24] } } :=
  codeSlice_at shardCode_ok (i := 216) rfl

theorem code_729 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[729]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1908],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 217) rfl

theorem code_730 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[730]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9609 1907 0 (PTX.Opnd.reg 1908) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 218) rfl

theorem code_731 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[731]? = some
    { guard := some (9609, false), op := PTX.Op.bra 733 true } :=
  codeSlice_at shardCode_ok (i := 219) rfl

theorem code_732 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[732]? = some
    { guard := none, op := PTX.Op.bra 730 true } :=
  codeSlice_at shardCode_ok (i := 220) rfl

theorem code_733 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[733]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1909, some 152], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 221) rfl

theorem code_734 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[734]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 153],
          srcs := [PTX.Opnd.reg 152] } } :=
  codeSlice_at shardCode_ok (i := 222) rfl

theorem code_735 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[735]? = some
    { guard := some (153, false), op := PTX.Op.bra 738 false } :=
  codeSlice_at shardCode_ok (i := 223) rfl

theorem code_736 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[736]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1910],
          srcs := [PTX.Opnd.imm 32768] } } :=
  codeSlice_at shardCode_ok (i := 224) rfl

theorem code_737 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[737]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 2535 8 (PTX.Opnd.reg 1910) (PTX.Opnd.imm 1) false true
        (PTX.MbarScope.cta) (some 7589) } :=
  codeSlice_at shardCode_ok (i := 225) rfl

theorem code_738 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[738]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1911, some 154], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 226) rfl

theorem code_739 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[739]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 155],
          srcs := [PTX.Opnd.reg 154] } } :=
  codeSlice_at shardCode_ok (i := 227) rfl

theorem code_740 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[740]? = some
    { guard := some (155, false), op := PTX.Op.bra 746 false } :=
  codeSlice_at shardCode_ok (i := 228) rfl

theorem code_741 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[741]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 7590 (PTX.Opnd.reg 7291)) } :=
  codeSlice_at shardCode_ok (i := 229) rfl

theorem code_742 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[742]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1912], srcs := [PTX.Opnd.reg 1087, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 230) rfl

theorem code_743 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[743]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7591],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 231) rfl

theorem code_744 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[744]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1913],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 232) rfl

theorem code_745 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[745]? = some
    { guard := none,
      op := PTX.Op.cpTensor false false 2535 35840 (PTX.Opnd.reg 7590) [PTX.Opnd.reg 1913,
          PTX.Opnd.reg 1912, PTX.Opnd.reg 7169] 2535 8 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 7591)) } :=
  codeSlice_at shardCode_ok (i := 233) rfl

theorem code_746 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[746]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1914, some 156], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 234) rfl

theorem code_747 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[747]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 157],
          srcs := [PTX.Opnd.reg 156] } } :=
  codeSlice_at shardCode_ok (i := 235) rfl

theorem code_748 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[748]? = some
    { guard := some (157, false), op := PTX.Op.bra 754 false } :=
  codeSlice_at shardCode_ok (i := 236) rfl

theorem code_749 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[749]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 7592 (PTX.Opnd.reg 7291)) } :=
  codeSlice_at shardCode_ok (i := 237) rfl

theorem code_750 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[750]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1915], srcs := [PTX.Opnd.reg 1087, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 238) rfl

theorem code_751 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[751]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7593],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 239) rfl

theorem code_752 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[752]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1916],
          srcs := [PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 240) rfl

theorem code_753 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[753]? = some
    { guard := none,
      op := PTX.Op.cpTensor false false 2535 52224 (PTX.Opnd.reg 7592) [PTX.Opnd.reg 1916,
          PTX.Opnd.reg 1915, PTX.Opnd.reg 7169] 2535 8 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 7593)) } :=
  codeSlice_at shardCode_ok (i := 241) rfl

theorem code_754 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[754]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1917], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 344] } } :=
  codeSlice_at shardCode_ok (i := 242) rfl

theorem code_755 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[755]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1918],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 243) rfl

theorem code_756 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[756]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9610 1917 0 (PTX.Opnd.reg 1918) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 244) rfl

theorem code_757 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[757]? = some
    { guard := some (9610, false), op := PTX.Op.bra 759 true } :=
  codeSlice_at shardCode_ok (i := 245) rfl

theorem code_758 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[758]? = some
    { guard := none, op := PTX.Op.bra 756 true } :=
  codeSlice_at shardCode_ok (i := 246) rfl

theorem code_759 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[759]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1919, some 158], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 247) rfl

theorem code_760 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[760]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 159],
          srcs := [PTX.Opnd.reg 158] } } :=
  codeSlice_at shardCode_ok (i := 248) rfl

theorem code_761 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[761]? = some
    { guard := some (159, false), op := PTX.Op.bra 764 false } :=
  codeSlice_at shardCode_ok (i := 249) rfl

theorem code_762 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[762]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1920],
          srcs := [PTX.Opnd.imm 32768] } } :=
  codeSlice_at shardCode_ok (i := 250) rfl

theorem code_763 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[763]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 2535 328 (PTX.Opnd.reg 1920) (PTX.Opnd.imm 1) false true
        (PTX.MbarScope.cta) (some 7594) } :=
  codeSlice_at shardCode_ok (i := 251) rfl

theorem code_764 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[764]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1115], srcs := [PTX.Opnd.reg 1087, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 252) rfl

theorem code_765 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[765]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1921, some 160], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 253) rfl

theorem code_766 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[766]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 161],
          srcs := [PTX.Opnd.reg 160] } } :=
  codeSlice_at shardCode_ok (i := 254) rfl

theorem code_767 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[767]? = some
    { guard := some (161, false), op := PTX.Op.bra 772 false } :=
  codeSlice_at shardCode_ok (i := 255) rfl

theorem code_768 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[768]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 7595 (PTX.Opnd.reg 7289)) } :=
  codeSlice_at shardCode_ok (i := 256) rfl

theorem code_769 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[769]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7596],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 257) rfl

theorem code_770 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[770]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1922],
          srcs := [PTX.Opnd.imm 1152] } } :=
  codeSlice_at shardCode_ok (i := 258) rfl

theorem code_771 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[771]? = some
    { guard := none,
      op := PTX.Op.cpTensor false false 2535 199680 (PTX.Opnd.reg 7595) [PTX.Opnd.reg 1922,
          PTX.Opnd.reg 1115, PTX.Opnd.reg 7169] 2535 328 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 7596)) } :=
  codeSlice_at shardCode_ok (i := 259) rfl

theorem code_772 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[772]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 1923, some 162], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 260) rfl

theorem code_773 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[773]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7177],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 261) rfl

theorem code_774 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[774]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 163],
          srcs := [PTX.Opnd.reg 162] } } :=
  codeSlice_at shardCode_ok (i := 262) rfl

theorem code_775 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[775]? = some
    { guard := some (163, false), op := PTX.Op.bra 780 false } :=
  codeSlice_at shardCode_ok (i := 263) rfl

theorem code_776 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[776]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 7597 (PTX.Opnd.reg 7289)) } :=
  codeSlice_at shardCode_ok (i := 264) rfl

theorem code_777 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[777]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7598],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 265) rfl

theorem code_778 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[778]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1924],
          srcs := [PTX.Opnd.imm 1216] } } :=
  codeSlice_at shardCode_ok (i := 266) rfl

theorem code_779 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[779]? = some
    { guard := none,
      op := PTX.Op.cpTensor false false 2535 216064 (PTX.Opnd.reg 7597) [PTX.Opnd.reg 1924,
          PTX.Opnd.reg 1115, PTX.Opnd.reg 7169] 2535 328 none (PTX.TensorMode.tile)
        (some (PTX.Opnd.reg 7598)) } :=
  codeSlice_at shardCode_ok (i := 267) rfl

theorem code_780 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[780]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1925], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 268) rfl

theorem code_781 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[781]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 1926],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 269) rfl

theorem code_782 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[782]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9611 1925 0 (PTX.Opnd.reg 1926) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 270) rfl

theorem code_783 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[783]? = some
    { guard := some (9611, false), op := PTX.Op.bra 785 true } :=
  codeSlice_at shardCode_ok (i := 271) rfl

theorem code_784 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[784]? = some
    { guard := none, op := PTX.Op.bra 782 true } :=
  codeSlice_at shardCode_ok (i := 272) rfl

theorem code_785 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[785]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9536],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 273) rfl

theorem code_786 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[786]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 774],
          srcs := [PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 274) rfl

theorem code_787 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[787]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 6],
          srcs := [PTX.Opnd.reg 774] } } :=
  codeSlice_at shardCode_ok (i := 275) rfl

theorem code_788 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[788]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7599], srcs := [PTX.Opnd.reg 9536, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 276) rfl

theorem code_789 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[789]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7600], srcs := [PTX.Opnd.reg 7295, PTX.Opnd.reg 7599] } } :=
  codeSlice_at shardCode_ok (i := 277) rfl

theorem code_790 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[790]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.s) 32, vec := 1,
          ext := PTX.MemExt.sign 64, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7600 64, off := 0 }, dsts := [some 7601], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 278) rfl

theorem code_791 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[791]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7602], srcs := [PTX.Opnd.reg 7294, PTX.Opnd.reg 7599] } } :=
  codeSlice_at shardCode_ok (i := 279) rfl

theorem code_792 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[792]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.s) 32, vec := 1,
          ext := PTX.MemExt.sign 64, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7602 64, off := 0 }, dsts := [some 7603], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 280) rfl

theorem code_793 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[793]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7604], srcs := [PTX.Opnd.reg 7499, PTX.Opnd.reg 7601] } } :=
  codeSlice_at shardCode_ok (i := 281) rfl

theorem code_794 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[794]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7605],
          srcs := [PTX.Opnd.reg 7497, PTX.Opnd.reg 7603, PTX.Opnd.reg 7604] } } :=
  codeSlice_at shardCode_ok (i := 282) rfl

theorem code_795 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[795]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7606], srcs := [PTX.Opnd.reg 7605, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 283) rfl

theorem code_796 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[796]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7607], srcs := [PTX.Opnd.reg 7301, PTX.Opnd.reg 7606] } } :=
  codeSlice_at shardCode_ok (i := 284) rfl

theorem code_797 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[797]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7608], srcs := [PTX.Opnd.reg 9536, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 285) rfl

theorem code_798 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[798]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7609], srcs := [PTX.Opnd.reg 7292, PTX.Opnd.reg 7608] } } :=
  codeSlice_at shardCode_ok (i := 286) rfl

theorem code_799 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[799]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7609 64, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 7607], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 287) rfl

theorem code_800 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[800]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9536],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 288) rfl

theorem code_801 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[801]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 774],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 289) rfl

theorem code_802 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[802]? = some
    { guard := some (6, false), op := PTX.Op.bra 787 false } :=
  codeSlice_at shardCode_ok (i := 290) rfl

theorem code_803 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[803]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 164], srcs := [PTX.Opnd.reg 1089, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 291) rfl

theorem code_804 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[804]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 2, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7292 64, off := 0 }, dsts := [some 1927, some 1928],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 292) rfl

theorem code_805 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[805]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1929], srcs := [PTX.Opnd.reg 1927, PTX.Opnd.imm 0, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 293) rfl

theorem code_806 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[806]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1930], srcs := [PTX.Opnd.reg 1928, PTX.Opnd.imm 0, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 294) rfl

theorem code_807 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[807]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7610],
          srcs := [PTX.Opnd.reg 1929, PTX.Opnd.reg 1930] } } :=
  codeSlice_at shardCode_ok (i := 295) rfl

theorem code_808 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[808]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 7611], srcs := [PTX.Opnd.reg 1082, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 296) rfl

theorem code_809 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[809]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7612], srcs := [PTX.Opnd.reg 7610, PTX.Opnd.reg 7611] } } :=
  codeSlice_at shardCode_ok (i := 297) rfl

theorem code_810 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[810]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 32768 7612 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1098))
        none } :=
  codeSlice_at shardCode_ok (i := 298) rfl

theorem code_811 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[811]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 49152 7612 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1098))
        none } :=
  codeSlice_at shardCode_ok (i := 299) rfl

theorem code_812 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[812]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1931], srcs := [PTX.Opnd.reg 1927, PTX.Opnd.imm 1, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 300) rfl

theorem code_813 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[813]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1932], srcs := [PTX.Opnd.reg 1928, PTX.Opnd.imm 1, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 301) rfl

theorem code_814 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[814]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7613],
          srcs := [PTX.Opnd.reg 1931, PTX.Opnd.reg 1932] } } :=
  codeSlice_at shardCode_ok (i := 302) rfl

theorem code_815 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[815]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7614], srcs := [PTX.Opnd.reg 7613, PTX.Opnd.reg 7611] } } :=
  codeSlice_at shardCode_ok (i := 303) rfl

theorem code_816 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[816]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 32768 7614 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1099))
        none } :=
  codeSlice_at shardCode_ok (i := 304) rfl

theorem code_817 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[817]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 49152 7614 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1099))
        none } :=
  codeSlice_at shardCode_ok (i := 305) rfl

theorem code_818 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[818]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1933], srcs := [PTX.Opnd.reg 1927, PTX.Opnd.imm 2, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 306) rfl

theorem code_819 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[819]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1934], srcs := [PTX.Opnd.reg 1928, PTX.Opnd.imm 2, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 307) rfl

theorem code_820 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[820]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7615],
          srcs := [PTX.Opnd.reg 1933, PTX.Opnd.reg 1934] } } :=
  codeSlice_at shardCode_ok (i := 308) rfl

theorem code_821 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[821]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7616], srcs := [PTX.Opnd.reg 7615, PTX.Opnd.reg 7611] } } :=
  codeSlice_at shardCode_ok (i := 309) rfl

theorem code_822 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[822]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 34816 7616 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1100))
        none } :=
  codeSlice_at shardCode_ok (i := 310) rfl

theorem code_823 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[823]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 51200 7616 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1100))
        none } :=
  codeSlice_at shardCode_ok (i := 311) rfl

theorem code_824 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[824]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1935], srcs := [PTX.Opnd.reg 1927, PTX.Opnd.imm 3, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 312) rfl

theorem code_825 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[825]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1936], srcs := [PTX.Opnd.reg 1928, PTX.Opnd.imm 3, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 313) rfl

theorem code_826 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[826]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7617],
          srcs := [PTX.Opnd.reg 1935, PTX.Opnd.reg 1936] } } :=
  codeSlice_at shardCode_ok (i := 314) rfl

theorem code_827 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[827]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7618], srcs := [PTX.Opnd.reg 7617, PTX.Opnd.reg 7611] } } :=
  codeSlice_at shardCode_ok (i := 315) rfl

theorem code_828 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[828]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 34816 7618 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1101))
        none } :=
  codeSlice_at shardCode_ok (i := 316) rfl

theorem code_829 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[829]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 51200 7618 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1101))
        none } :=
  codeSlice_at shardCode_ok (i := 317) rfl

theorem code_830 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[830]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1937], srcs := [PTX.Opnd.reg 1927, PTX.Opnd.imm 4, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 318) rfl

theorem code_831 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[831]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1938], srcs := [PTX.Opnd.reg 1928, PTX.Opnd.imm 4, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 319) rfl

theorem code_832 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[832]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7619],
          srcs := [PTX.Opnd.reg 1937, PTX.Opnd.reg 1938] } } :=
  codeSlice_at shardCode_ok (i := 320) rfl

theorem code_833 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[833]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7620], srcs := [PTX.Opnd.reg 7619, PTX.Opnd.reg 7611] } } :=
  codeSlice_at shardCode_ok (i := 321) rfl

theorem code_834 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[834]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 36864 7620 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1102))
        none } :=
  codeSlice_at shardCode_ok (i := 322) rfl

theorem code_835 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[835]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 53248 7620 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1102))
        none } :=
  codeSlice_at shardCode_ok (i := 323) rfl

theorem code_836 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[836]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1939], srcs := [PTX.Opnd.reg 1927, PTX.Opnd.imm 5, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 324) rfl

theorem code_837 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[837]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1940], srcs := [PTX.Opnd.reg 1928, PTX.Opnd.imm 5, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 325) rfl

theorem code_838 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[838]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7621],
          srcs := [PTX.Opnd.reg 1939, PTX.Opnd.reg 1940] } } :=
  codeSlice_at shardCode_ok (i := 326) rfl

theorem code_839 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[839]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7622], srcs := [PTX.Opnd.reg 7621, PTX.Opnd.reg 7611] } } :=
  codeSlice_at shardCode_ok (i := 327) rfl

theorem code_840 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[840]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 36864 7622 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1103))
        none } :=
  codeSlice_at shardCode_ok (i := 328) rfl

theorem code_841 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[841]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 53248 7622 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1103))
        none } :=
  codeSlice_at shardCode_ok (i := 329) rfl

theorem code_842 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[842]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1941], srcs := [PTX.Opnd.reg 1927, PTX.Opnd.imm 6, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 330) rfl

theorem code_843 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[843]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1942], srcs := [PTX.Opnd.reg 1928, PTX.Opnd.imm 6, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 331) rfl

theorem code_844 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[844]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7623],
          srcs := [PTX.Opnd.reg 1941, PTX.Opnd.reg 1942] } } :=
  codeSlice_at shardCode_ok (i := 332) rfl

theorem code_845 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[845]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7624], srcs := [PTX.Opnd.reg 7623, PTX.Opnd.reg 7611] } } :=
  codeSlice_at shardCode_ok (i := 333) rfl

theorem code_846 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[846]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 38912 7624 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1104))
        none } :=
  codeSlice_at shardCode_ok (i := 334) rfl

theorem code_847 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[847]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 55296 7624 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1104))
        none } :=
  codeSlice_at shardCode_ok (i := 335) rfl

theorem code_848 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[848]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1943], srcs := [PTX.Opnd.reg 1927, PTX.Opnd.imm 7, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 336) rfl

theorem code_849 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[849]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1944], srcs := [PTX.Opnd.reg 1928, PTX.Opnd.imm 7, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 337) rfl

theorem code_850 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[850]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7625],
          srcs := [PTX.Opnd.reg 1943, PTX.Opnd.reg 1944] } } :=
  codeSlice_at shardCode_ok (i := 338) rfl

theorem code_851 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[851]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7626], srcs := [PTX.Opnd.reg 7625, PTX.Opnd.reg 7611] } } :=
  codeSlice_at shardCode_ok (i := 339) rfl

theorem code_852 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[852]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 38912 7626 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1105))
        none } :=
  codeSlice_at shardCode_ok (i := 340) rfl

theorem code_853 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[853]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 55296 7626 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1105))
        none } :=
  codeSlice_at shardCode_ok (i := 341) rfl

theorem code_854 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[854]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 2, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7292 64, off := 8 }, dsts := [some 1945, some 1946],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 342) rfl

theorem code_855 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[855]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1947], srcs := [PTX.Opnd.reg 1945, PTX.Opnd.imm 0, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 343) rfl

theorem code_856 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[856]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1948], srcs := [PTX.Opnd.reg 1946, PTX.Opnd.imm 0, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 344) rfl

theorem code_857 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[857]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7627],
          srcs := [PTX.Opnd.reg 1947, PTX.Opnd.reg 1948] } } :=
  codeSlice_at shardCode_ok (i := 345) rfl

theorem code_858 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[858]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7628], srcs := [PTX.Opnd.reg 7627, PTX.Opnd.reg 7611] } } :=
  codeSlice_at shardCode_ok (i := 346) rfl

theorem code_859 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[859]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 40960 7628 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1106))
        none } :=
  codeSlice_at shardCode_ok (i := 347) rfl

theorem code_860 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[860]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 57344 7628 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1106))
        none } :=
  codeSlice_at shardCode_ok (i := 348) rfl

theorem code_861 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[861]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1949], srcs := [PTX.Opnd.reg 1945, PTX.Opnd.imm 1, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 349) rfl

theorem code_862 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[862]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1950], srcs := [PTX.Opnd.reg 1946, PTX.Opnd.imm 1, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 350) rfl

theorem code_863 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[863]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7629],
          srcs := [PTX.Opnd.reg 1949, PTX.Opnd.reg 1950] } } :=
  codeSlice_at shardCode_ok (i := 351) rfl

theorem code_864 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[864]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7630], srcs := [PTX.Opnd.reg 7629, PTX.Opnd.reg 7611] } } :=
  codeSlice_at shardCode_ok (i := 352) rfl

theorem code_865 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[865]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 40960 7630 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1107))
        none } :=
  codeSlice_at shardCode_ok (i := 353) rfl

theorem code_866 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[866]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 57344 7630 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1107))
        none } :=
  codeSlice_at shardCode_ok (i := 354) rfl

theorem code_867 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[867]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1951], srcs := [PTX.Opnd.reg 1945, PTX.Opnd.imm 2, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 355) rfl

theorem code_868 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[868]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1952], srcs := [PTX.Opnd.reg 1946, PTX.Opnd.imm 2, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 356) rfl

theorem code_869 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[869]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7631],
          srcs := [PTX.Opnd.reg 1951, PTX.Opnd.reg 1952] } } :=
  codeSlice_at shardCode_ok (i := 357) rfl

theorem code_870 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[870]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7632], srcs := [PTX.Opnd.reg 7631, PTX.Opnd.reg 7611] } } :=
  codeSlice_at shardCode_ok (i := 358) rfl

theorem code_871 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[871]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 43008 7632 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1108))
        none } :=
  codeSlice_at shardCode_ok (i := 359) rfl

theorem code_872 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[872]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 59392 7632 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1108))
        none } :=
  codeSlice_at shardCode_ok (i := 360) rfl

theorem code_873 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[873]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1953], srcs := [PTX.Opnd.reg 1945, PTX.Opnd.imm 3, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 361) rfl

theorem code_874 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[874]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1954], srcs := [PTX.Opnd.reg 1946, PTX.Opnd.imm 3, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 362) rfl

theorem code_875 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[875]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7633],
          srcs := [PTX.Opnd.reg 1953, PTX.Opnd.reg 1954] } } :=
  codeSlice_at shardCode_ok (i := 363) rfl

theorem code_876 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[876]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7634], srcs := [PTX.Opnd.reg 7633, PTX.Opnd.reg 7611] } } :=
  codeSlice_at shardCode_ok (i := 364) rfl

theorem code_877 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[877]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 43008 7634 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1109))
        none } :=
  codeSlice_at shardCode_ok (i := 365) rfl

theorem code_878 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[878]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 59392 7634 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1109))
        none } :=
  codeSlice_at shardCode_ok (i := 366) rfl

theorem code_879 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[879]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1955], srcs := [PTX.Opnd.reg 1945, PTX.Opnd.imm 4, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 367) rfl

theorem code_880 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[880]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1956], srcs := [PTX.Opnd.reg 1946, PTX.Opnd.imm 4, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 368) rfl

theorem code_881 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[881]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7635],
          srcs := [PTX.Opnd.reg 1955, PTX.Opnd.reg 1956] } } :=
  codeSlice_at shardCode_ok (i := 369) rfl

theorem code_882 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[882]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7636], srcs := [PTX.Opnd.reg 7635, PTX.Opnd.reg 7611] } } :=
  codeSlice_at shardCode_ok (i := 370) rfl

theorem code_883 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[883]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 45056 7636 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1110))
        none } :=
  codeSlice_at shardCode_ok (i := 371) rfl

theorem code_884 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[884]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 61440 7636 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1110))
        none } :=
  codeSlice_at shardCode_ok (i := 372) rfl

theorem code_885 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[885]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1957], srcs := [PTX.Opnd.reg 1945, PTX.Opnd.imm 5, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 373) rfl

theorem code_886 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[886]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1958], srcs := [PTX.Opnd.reg 1946, PTX.Opnd.imm 5, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 374) rfl

theorem code_887 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[887]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7637],
          srcs := [PTX.Opnd.reg 1957, PTX.Opnd.reg 1958] } } :=
  codeSlice_at shardCode_ok (i := 375) rfl

theorem code_888 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[888]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7638], srcs := [PTX.Opnd.reg 7637, PTX.Opnd.reg 7611] } } :=
  codeSlice_at shardCode_ok (i := 376) rfl

theorem code_889 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[889]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 45056 7638 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1111))
        none } :=
  codeSlice_at shardCode_ok (i := 377) rfl

theorem code_890 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[890]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 61440 7638 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1111))
        none } :=
  codeSlice_at shardCode_ok (i := 378) rfl

theorem code_891 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[891]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1959], srcs := [PTX.Opnd.reg 1945, PTX.Opnd.imm 6, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 379) rfl

theorem code_892 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[892]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1960], srcs := [PTX.Opnd.reg 1946, PTX.Opnd.imm 6, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 380) rfl

theorem code_893 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[893]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7639],
          srcs := [PTX.Opnd.reg 1959, PTX.Opnd.reg 1960] } } :=
  codeSlice_at shardCode_ok (i := 381) rfl

theorem code_894 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[894]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7640], srcs := [PTX.Opnd.reg 7639, PTX.Opnd.reg 7611] } } :=
  codeSlice_at shardCode_ok (i := 382) rfl

theorem code_895 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[895]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 47104 7640 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1112))
        none } :=
  codeSlice_at shardCode_ok (i := 383) rfl

theorem code_896 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[896]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1083 63488 7640 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1112))
        none } :=
  codeSlice_at shardCode_ok (i := 384) rfl

theorem code_897 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[897]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1961], srcs := [PTX.Opnd.reg 1945, PTX.Opnd.imm 7, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 385) rfl

theorem code_898 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[898]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 1962], srcs := [PTX.Opnd.reg 1946, PTX.Opnd.imm 7, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 386) rfl

theorem code_899 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[899]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7641],
          srcs := [PTX.Opnd.reg 1961, PTX.Opnd.reg 1962] } } :=
  codeSlice_at shardCode_ok (i := 387) rfl

theorem code_900 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[900]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7642], srcs := [PTX.Opnd.reg 7641, PTX.Opnd.reg 7611] } } :=
  codeSlice_at shardCode_ok (i := 388) rfl

theorem code_901 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[901]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 47104 7642 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1113))
        none } :=
  codeSlice_at shardCode_ok (i := 389) rfl

theorem code_902 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[902]? = some
    { guard := none,
      op := PTX.Op.cpAsync 1084 63488 7642 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1113))
        none } :=
  codeSlice_at shardCode_ok (i := 390) rfl

theorem code_903 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[903]? = some
    { guard := none, op := PTX.Op.cpAsyncCommit } :=
  codeSlice_at shardCode_ok (i := 391) rfl

theorem code_904 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[904]? = some
    { guard := none, op := PTX.Op.cpAsyncArrive true 2535 40 false } :=
  codeSlice_at shardCode_ok (i := 392) rfl

theorem code_905 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[905]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 165], srcs := [PTX.Opnd.reg 1088, PTX.Opnd.imm 10] } } :=
  codeSlice_at shardCode_ok (i := 393) rfl

theorem code_906 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[906]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 7],
          srcs := [PTX.Opnd.reg 165, PTX.Opnd.reg 164] } } :=
  codeSlice_at shardCode_ok (i := 394) rfl

theorem code_907 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[907]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1116], srcs := [PTX.Opnd.reg 1088, PTX.Opnd.imm (-2)] } } :=
  codeSlice_at shardCode_ok (i := 395) rfl

theorem code_908 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[908]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 166], srcs := [PTX.Opnd.reg 1088, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 396) rfl

theorem code_909 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[909]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7180],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 397) rfl

theorem code_910 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[910]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7179],
          srcs := [PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 398) rfl

theorem code_911 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[911]? = some
    { guard := some (166, false), op := PTX.Op.bra 1353 false } :=
  codeSlice_at shardCode_ok (i := 399) rfl

theorem code_912 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[912]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1117], srcs := [PTX.Opnd.reg 1089, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 400) (by kernel_rfl)

theorem code_913 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[913]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7174],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 401) (by kernel_rfl)

theorem code_914 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[914]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7179],
          srcs := [PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 402) (by kernel_rfl)

theorem code_915 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[915]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7180],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 403) (by kernel_rfl)

theorem code_916 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[916]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7178],
          srcs := [PTX.Opnd.reg 7177] } } :=
  codeSlice_at shardCode_ok (i := 404) (by kernel_rfl)

theorem code_917 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[917]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1963], srcs := [PTX.Opnd.reg 1116, PTX.Opnd.reg 7174] } } :=
  codeSlice_at shardCode_ok (i := 405) (by kernel_rfl)

theorem code_918 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[918]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1118], srcs := [PTX.Opnd.reg 1963, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 406) (by kernel_rfl)

theorem code_919 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[919]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7175],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 407) (by kernel_rfl)

theorem code_920 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[920]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 775],
          srcs := [PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 408) (by kernel_rfl)

theorem code_921 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[921]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 8],
          srcs := [PTX.Opnd.reg 775] } } :=
  codeSlice_at shardCode_ok (i := 409) (by kernel_rfl)

theorem code_922 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[922]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1964], srcs := [PTX.Opnd.reg 7175, PTX.Opnd.imm 6] } } :=
  codeSlice_at shardCode_ok (i := 410) (by kernel_rfl)

theorem code_923 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[923]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1965], srcs := [PTX.Opnd.reg 1061, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 411) (by kernel_rfl)

theorem code_924 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[924]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1966], srcs := [PTX.Opnd.reg 1965, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 412) (by kernel_rfl)

theorem code_925 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[925]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1967], srcs := [PTX.Opnd.reg 1061, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 413) (by kernel_rfl)

theorem code_926 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[926]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1119], srcs := [PTX.Opnd.reg 1967, PTX.Opnd.imm 56] } } :=
  codeSlice_at shardCode_ok (i := 414) (by kernel_rfl)

theorem code_927 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[927]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1968], srcs := [PTX.Opnd.reg 1966, PTX.Opnd.reg 1119] } } :=
  codeSlice_at shardCode_ok (i := 415) (by kernel_rfl)

theorem code_928 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[928]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1969], srcs := [PTX.Opnd.reg 1968, PTX.Opnd.reg 1118] } } :=
  codeSlice_at shardCode_ok (i := 416) (by kernel_rfl)

theorem code_929 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[929]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1120], srcs := [PTX.Opnd.reg 1969, PTX.Opnd.reg 1964] } } :=
  codeSlice_at shardCode_ok (i := 417) (by kernel_rfl)

theorem code_930 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[930]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 64, src := PTX.DType.int (PTX.IType.u) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 7643, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1120] } } :=
  codeSlice_at shardCode_ok (i := 418) (by kernel_rfl)

theorem code_931 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[931]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7644], srcs := [PTX.Opnd.reg 7302, PTX.Opnd.reg 7643] } } :=
  codeSlice_at shardCode_ok (i := 419) (by kernel_rfl)

theorem code_932 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[932]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [none, some 1970], srcs := [PTX.Opnd.reg 7644] } } :=
  codeSlice_at shardCode_ok (i := 420) (by kernel_rfl)

theorem code_933 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[933]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1971], srcs := [PTX.Opnd.reg 1120, PTX.Opnd.reg 1970] } } :=
  codeSlice_at shardCode_ok (i := 421) (by kernel_rfl)

theorem code_934 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[934]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1972], srcs := [PTX.Opnd.reg 1971, PTX.Opnd.reg 1093] } } :=
  codeSlice_at shardCode_ok (i := 422) (by kernel_rfl)

theorem code_935 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[935]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1973], srcs := [PTX.Opnd.reg 1972, PTX.Opnd.reg 1970] } } :=
  codeSlice_at shardCode_ok (i := 423) (by kernel_rfl)

theorem code_936 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[936]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1121], srcs := [PTX.Opnd.reg 1973, PTX.Opnd.reg 1094] } } :=
  codeSlice_at shardCode_ok (i := 424) (by kernel_rfl)

theorem code_937 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[937]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ge) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 167],
          srcs := [PTX.Opnd.reg 1120, PTX.Opnd.reg 1086] } } :=
  codeSlice_at shardCode_ok (i := 425) (by kernel_rfl)

theorem code_938 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[938]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7176],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 426) (by kernel_rfl)

theorem code_939 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[939]? = some
    { guard := some (167, false), op := PTX.Op.bra 947 false } :=
  codeSlice_at shardCode_ok (i := 427) (by kernel_rfl)

theorem code_940 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[940]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.s) 64, src := PTX.DType.int (PTX.IType.s) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 7645, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 7170] } } :=
  codeSlice_at shardCode_ok (i := 428) (by kernel_rfl)

theorem code_941 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[941]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7646], srcs := [PTX.Opnd.reg 7505, PTX.Opnd.reg 7645] } } :=
  codeSlice_at shardCode_ok (i := 429) (by kernel_rfl)

theorem code_942 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[942]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7647], srcs := [PTX.Opnd.reg 7646, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 430) (by kernel_rfl)

theorem code_943 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[943]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7648], srcs := [PTX.Opnd.reg 7504, PTX.Opnd.reg 7647] } } :=
  codeSlice_at shardCode_ok (i := 431) (by kernel_rfl)

theorem code_944 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[944]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 7649], srcs := [PTX.Opnd.reg 1121, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 432) (by kernel_rfl)

theorem code_945 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[945]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7650], srcs := [PTX.Opnd.reg 7648, PTX.Opnd.reg 7649] } } :=
  codeSlice_at shardCode_ok (i := 433) (by kernel_rfl)

theorem code_946 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[946]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7650 64, off := 0 }, dsts := [some 7176], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 434) (by kernel_rfl)

theorem code_947 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[947]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 7651], srcs := [PTX.Opnd.reg 7175, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 435) (by kernel_rfl)

theorem code_948 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[948]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7652], srcs := [PTX.Opnd.reg 7295, PTX.Opnd.reg 7651] } } :=
  codeSlice_at shardCode_ok (i := 436) (by kernel_rfl)

theorem code_949 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[949]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7652 64, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 7176], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 437) (by kernel_rfl)

theorem code_950 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[950]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7653], srcs := [PTX.Opnd.reg 7294, PTX.Opnd.reg 7651] } } :=
  codeSlice_at shardCode_ok (i := 438) (by kernel_rfl)

theorem code_951 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[951]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1974], srcs := [PTX.Opnd.reg 1121, PTX.Opnd.reg 1663] } } :=
  codeSlice_at shardCode_ok (i := 439) (by kernel_rfl)

theorem code_952 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[952]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1975], srcs := [PTX.Opnd.reg 1120, PTX.Opnd.reg 1974] } } :=
  codeSlice_at shardCode_ok (i := 440) (by kernel_rfl)

theorem code_953 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[953]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7653 64, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 1975], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 441) (by kernel_rfl)

theorem code_954 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[954]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7175],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 442) (by kernel_rfl)

theorem code_955 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[955]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 775],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 443) (by kernel_rfl)

theorem code_956 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[956]? = some
    { guard := some (8, false), op := PTX.Op.bra 921 false } :=
  codeSlice_at shardCode_ok (i := 444) (by kernel_rfl)

theorem code_957 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[957]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1977], srcs := [PTX.Opnd.reg 7179, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 445) (by kernel_rfl)

theorem code_958 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[958]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1122], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 1977] } } :=
  codeSlice_at shardCode_ok (i := 446) (by kernel_rfl)

theorem code_959 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[959]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1976], srcs := [PTX.Opnd.reg 1122, PTX.Opnd.imm 56] } } :=
  codeSlice_at shardCode_ok (i := 447) (by kernel_rfl)

theorem code_960 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[960]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9612 1976 0 (PTX.Opnd.reg 7180) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 448) (by kernel_rfl)

theorem code_961 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[961]? = some
    { guard := some (9612, false), op := PTX.Op.bra 963 true } :=
  codeSlice_at shardCode_ok (i := 449) (by kernel_rfl)

theorem code_962 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[962]? = some
    { guard := none, op := PTX.Op.bra 960 true } :=
  codeSlice_at shardCode_ok (i := 450) (by kernel_rfl)

theorem code_963 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[963]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9537],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 451) (by kernel_rfl)

theorem code_964 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[964]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 776],
          srcs := [PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 452) (by kernel_rfl)

theorem code_965 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[965]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 9],
          srcs := [PTX.Opnd.reg 776] } } :=
  codeSlice_at shardCode_ok (i := 453) (by kernel_rfl)

theorem code_966 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[966]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7654], srcs := [PTX.Opnd.reg 9537, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 454) (by kernel_rfl)

theorem code_967 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[967]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7655], srcs := [PTX.Opnd.reg 7295, PTX.Opnd.reg 7654] } } :=
  codeSlice_at shardCode_ok (i := 455) (by kernel_rfl)

theorem code_968 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[968]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.s) 32, vec := 1,
          ext := PTX.MemExt.sign 64, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7655 64, off := 0 }, dsts := [some 7656], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 456) (by kernel_rfl)

theorem code_969 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[969]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7657], srcs := [PTX.Opnd.reg 7294, PTX.Opnd.reg 7654] } } :=
  codeSlice_at shardCode_ok (i := 457) (by kernel_rfl)

theorem code_970 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[970]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.s) 32, vec := 1,
          ext := PTX.MemExt.sign 64, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7657 64, off := 0 }, dsts := [some 7658], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 458) (by kernel_rfl)

theorem code_971 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[971]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7659], srcs := [PTX.Opnd.reg 7495, PTX.Opnd.reg 7656] } } :=
  codeSlice_at shardCode_ok (i := 459) (by kernel_rfl)

theorem code_972 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[972]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7660],
          srcs := [PTX.Opnd.reg 7493, PTX.Opnd.reg 7658, PTX.Opnd.reg 7659] } } :=
  codeSlice_at shardCode_ok (i := 460) (by kernel_rfl)

theorem code_973 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[973]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7661], srcs := [PTX.Opnd.reg 7660, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 461) (by kernel_rfl)

theorem code_974 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[974]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7662], srcs := [PTX.Opnd.reg 7300, PTX.Opnd.reg 7661] } } :=
  codeSlice_at shardCode_ok (i := 462) (by kernel_rfl)

theorem code_975 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[975]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 7663], srcs := [PTX.Opnd.reg 9537, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 463) (by kernel_rfl)

theorem code_976 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[976]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7664], srcs := [PTX.Opnd.reg 7293, PTX.Opnd.reg 7663] } } :=
  codeSlice_at shardCode_ok (i := 464) (by kernel_rfl)

theorem code_977 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[977]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7664 64, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 7662], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 465) (by kernel_rfl)

theorem code_978 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[978]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9537],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 466) (by kernel_rfl)

theorem code_979 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[979]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.pred, dsts := [some 776],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 467) (by kernel_rfl)

theorem code_980 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[980]? = some
    { guard := some (9, false), op := PTX.Op.bra 965 false } :=
  codeSlice_at shardCode_ok (i := 468) (by kernel_rfl)

theorem code_981 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[981]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1978], srcs := [PTX.Opnd.reg 1061, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 469) (by kernel_rfl)

theorem code_982 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[982]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1979], srcs := [PTX.Opnd.reg 1978, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 470) (by kernel_rfl)

theorem code_983 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[983]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1980], srcs := [PTX.Opnd.reg 1119, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 471) (by kernel_rfl)

theorem code_984 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[984]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1981], srcs := [PTX.Opnd.reg 1061, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 472) (by kernel_rfl)

theorem code_985 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[985]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1982], srcs := [PTX.Opnd.reg 1981, PTX.Opnd.imm 896] } } :=
  codeSlice_at shardCode_ok (i := 473) (by kernel_rfl)

theorem code_986 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[986]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1983], srcs := [PTX.Opnd.reg 1982, PTX.Opnd.reg 1980] } } :=
  codeSlice_at shardCode_ok (i := 474) (by kernel_rfl)

theorem code_987 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[987]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1984], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 1983] } } :=
  codeSlice_at shardCode_ok (i := 475) (by kernel_rfl)

theorem code_988 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[988]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1985], srcs := [PTX.Opnd.reg 1984, PTX.Opnd.imm 69632] } } :=
  codeSlice_at shardCode_ok (i := 476) (by kernel_rfl)

theorem code_989 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[989]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1986], srcs := [PTX.Opnd.reg 1985, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 477) (by kernel_rfl)

theorem code_990 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[990]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1987], srcs := [PTX.Opnd.reg 1986, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 478) (by kernel_rfl)

theorem code_991 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[991]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1988], srcs := [PTX.Opnd.reg 1987, PTX.Opnd.reg 1985] } } :=
  codeSlice_at shardCode_ok (i := 479) (by kernel_rfl)

theorem code_992 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[992]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1989], srcs := [PTX.Opnd.reg 1984, PTX.Opnd.imm 68608] } } :=
  codeSlice_at shardCode_ok (i := 480) (by kernel_rfl)

theorem code_993 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[993]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 1990], srcs := [PTX.Opnd.reg 1989, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 481) (by kernel_rfl)

theorem code_994 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[994]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1991], srcs := [PTX.Opnd.reg 1990, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 482) (by kernel_rfl)

theorem code_995 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[995]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1992], srcs := [PTX.Opnd.reg 1991, PTX.Opnd.reg 1989] } } :=
  codeSlice_at shardCode_ok (i := 483) (by kernel_rfl)

theorem code_996 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[996]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1993], srcs := [PTX.Opnd.reg 1116, PTX.Opnd.reg 7174] } } :=
  codeSlice_at shardCode_ok (i := 484) (by kernel_rfl)

theorem code_997 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[997]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1994], srcs := [PTX.Opnd.reg 1993, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 485) (by kernel_rfl)

theorem code_998 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[998]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1995], srcs := [PTX.Opnd.reg 1979, PTX.Opnd.reg 1994] } } :=
  codeSlice_at shardCode_ok (i := 486) (by kernel_rfl)

theorem code_999 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[999]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1996], srcs := [PTX.Opnd.reg 1086, PTX.Opnd.reg 1995] } } :=
  codeSlice_at shardCode_ok (i := 487) (by kernel_rfl)

theorem code_1000 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1000]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 168], srcs := [PTX.Opnd.reg 1993, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 488) (by kernel_rfl)

theorem code_1001 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1001]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1997],
          srcs := [PTX.Opnd.imm 0, PTX.Opnd.reg 1996, PTX.Opnd.reg 168] } } :=
  codeSlice_at shardCode_ok (i := 489) (by kernel_rfl)

theorem code_1002 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1002]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 169], srcs := [PTX.Opnd.reg 1997, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 490) (by kernel_rfl)

theorem code_1003 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1003]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.local), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 2, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7293 64, off := 0 }, dsts := [some 1998, some 1999],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 491) (by kernel_rfl)

theorem code_1004 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1004]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2000], srcs := [PTX.Opnd.reg 1998, PTX.Opnd.imm 0, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 492) (by kernel_rfl)

theorem code_1005 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1005]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2001], srcs := [PTX.Opnd.reg 1999, PTX.Opnd.imm 0, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 493) (by kernel_rfl)

theorem code_1006 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1006]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7665],
          srcs := [PTX.Opnd.reg 2000, PTX.Opnd.reg 2001] } } :=
  codeSlice_at shardCode_ok (i := 494) (by kernel_rfl)

theorem code_1007 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1007]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 7666], srcs := [PTX.Opnd.reg 1119, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 495) (by kernel_rfl)

theorem code_1008 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1008]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7667], srcs := [PTX.Opnd.reg 7665, PTX.Opnd.reg 7666] } } :=
  codeSlice_at shardCode_ok (i := 496) (by kernel_rfl)

theorem code_1009 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1009]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2002], srcs := [PTX.Opnd.reg 7179, PTX.Opnd.imm 15] } } :=
  codeSlice_at shardCode_ok (i := 497) (by kernel_rfl)

theorem code_1010 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1010]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2003], srcs := [PTX.Opnd.reg 1992, PTX.Opnd.reg 2002] } } :=
  codeSlice_at shardCode_ok (i := 498) (by kernel_rfl)

theorem code_1011 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1011]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1123],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 169] } } :=
  codeSlice_at shardCode_ok (i := 499) (by kernel_rfl)

theorem code_1012 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1012]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2003 0 7667 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1123))
        none } :=
  codeSlice_at shardCode_ok (i := 500) (by kernel_rfl)

theorem code_1013 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1013]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2003 16384 7667 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1123))
        none } :=
  codeSlice_at shardCode_ok (i := 501) (by kernel_rfl)

theorem code_1014 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1014]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 170], srcs := [PTX.Opnd.reg 1997, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 502) (by kernel_rfl)

theorem code_1015 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1015]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2004], srcs := [PTX.Opnd.reg 1998, PTX.Opnd.imm 1, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 503) (by kernel_rfl)

theorem code_1016 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1016]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2005], srcs := [PTX.Opnd.reg 1999, PTX.Opnd.imm 1, PTX.Opnd.imm 6175],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 504) (by kernel_rfl)

theorem code_1017 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1017]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7668],
          srcs := [PTX.Opnd.reg 2004, PTX.Opnd.reg 2005] } } :=
  codeSlice_at shardCode_ok (i := 505) (by kernel_rfl)

theorem code_1018 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1018]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7669], srcs := [PTX.Opnd.reg 7668, PTX.Opnd.reg 7666] } } :=
  codeSlice_at shardCode_ok (i := 506) (by kernel_rfl)

theorem code_1019 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1019]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2006], srcs := [PTX.Opnd.reg 1988, PTX.Opnd.reg 2002] } } :=
  codeSlice_at shardCode_ok (i := 507) (by kernel_rfl)

theorem code_1020 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1020]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1124],
          srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm 0, PTX.Opnd.reg 170] } } :=
  codeSlice_at shardCode_ok (i := 508) (by kernel_rfl)

theorem code_1021 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1021]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2006 0 7669 0 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1124))
        none } :=
  codeSlice_at shardCode_ok (i := 509) (by kernel_rfl)

theorem code_1022 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1022]? = some
    { guard := none,
      op := PTX.Op.cpAsync 2006 16384 7669 128 16 (PTX.CpAsyncSource.size (PTX.Opnd.reg 1124))
        none } :=
  codeSlice_at shardCode_ok (i := 510) (by kernel_rfl)

theorem code_1023 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1023]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 171], srcs := [PTX.Opnd.reg 1997, PTX.Opnd.imm 16] } } :=
  codeSlice_at shardCode_ok (i := 511) (by kernel_rfl)

end PTX.Kernels.TmlFa4Fwd.Flow

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.Fp16Gemm8192.Proof.Cert.Shard1

@[expose] public section

namespace PTX.Kernels.Fp16Gemm8192.Flow
open PTX PTX.V5.Cert PTX.Kernels.Fp16Gemm8192.Proof.Shard1

theorem code_512 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[512]? = some
    { guard := some (1004, false),
      op := PTX.Op.mbarArrive 855 0 (PTX.Opnd.imm 0) (PTX.Opnd.imm 1) true true (PTX.MbarScope.cta)
        none } :=
  codeSlice_at shardCode_ok (i := 0) (by kernel_rfl)

theorem code_513 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[513]? = some
    { guard := none,
      op := PTX.Op.mbarWait 1005 857 0 (PTX.Opnd.reg 882) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 1) (by kernel_rfl)

theorem code_514 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[514]? = some
    { guard := some (1005, false), op := PTX.Op.bra 516 true } :=
  codeSlice_at shardCode_ok (i := 2) (by kernel_rfl)

theorem code_515 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[515]? = some
    { guard := none, op := PTX.Op.bra 513 true } :=
  codeSlice_at shardCode_ok (i := 3) (by kernel_rfl)

theorem code_516 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[516]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 886],
          srcs := [PTX.Opnd.reg 884] } } :=
  codeSlice_at shardCode_ok (i := 4) (by kernel_rfl)

theorem code_517 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[517]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 871],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 5) (by kernel_rfl)

theorem code_518 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[518]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 859], srcs := [PTX.Opnd.reg 871, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 6) (by kernel_rfl)

theorem code_519 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[519]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 860],
          srcs := [PTX.Opnd.imm 10000000] } } :=
  codeSlice_at shardCode_ok (i := 7) (by kernel_rfl)

theorem code_520 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[520]? = some
    { guard := none,
      op := PTX.Op.mbarWait 1006 859 0 (PTX.Opnd.reg 885) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 8) (by kernel_rfl)

theorem code_521 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[521]? = some
    { guard := some (1006, false), op := PTX.Op.bra 523 true } :=
  codeSlice_at shardCode_ok (i := 9) (by kernel_rfl)

theorem code_522 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[522]? = some
    { guard := none, op := PTX.Op.bra 520 true } :=
  codeSlice_at shardCode_ok (i := 10) (by kernel_rfl)

theorem code_523 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[523]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 862],
          srcs := [PTX.Opnd.imm 272629776] } } :=
  codeSlice_at shardCode_ok (i := 11) (by kernel_rfl)

theorem code_524 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[524]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 863],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 12) (by kernel_rfl)

theorem code_525 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[525]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1007], srcs := [PTX.Opnd.reg 886, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 13) (by kernel_rfl)

theorem code_526 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[526]? = some
    { guard := none,
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.two, ws := false, kind := PTX.MmaKind.f16, d := 861,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 934), bdesc := PTX.Opnd.reg 935,
          idesc := PTX.Opnd.reg 862,
          mask := [PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863,
              PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863],
          enableD := PTX.Opnd.reg 1007, zeroColumnMask := none,
          collectorA := PTX.MmaCollector.discard, collectorB := PTX.MmaCollector.discard,
          bBuffer := 0, ashift := false, sparse := none, scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 14) (by kernel_rfl)

theorem code_527 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[527]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 886],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 15) (by kernel_rfl)

theorem code_528 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[528]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1008], srcs := [PTX.Opnd.reg 886, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 16) (by kernel_rfl)

theorem code_529 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[529]? = some
    { guard := none,
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.two, ws := false, kind := PTX.MmaKind.f16, d := 861,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 936), bdesc := PTX.Opnd.reg 937,
          idesc := PTX.Opnd.reg 862,
          mask := [PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863,
              PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863],
          enableD := PTX.Opnd.reg 1008, zeroColumnMask := none,
          collectorA := PTX.MmaCollector.discard, collectorB := PTX.MmaCollector.discard,
          bBuffer := 0, ashift := false, sparse := none, scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 17) (by kernel_rfl)

theorem code_530 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[530]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 939],
          srcs := [PTX.Opnd.reg 898, PTX.Opnd.imm 4611756662049472516] } } :=
  codeSlice_at shardCode_ok (i := 18) (by kernel_rfl)

theorem code_531 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[531]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1009], srcs := [PTX.Opnd.reg 886, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 19) (by kernel_rfl)

theorem code_532 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[532]? = some
    { guard := none,
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.two, ws := false, kind := PTX.MmaKind.f16, d := 861,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 938), bdesc := PTX.Opnd.reg 939,
          idesc := PTX.Opnd.reg 862,
          mask := [PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863,
              PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863],
          enableD := PTX.Opnd.reg 1009, zeroColumnMask := none,
          collectorA := PTX.MmaCollector.discard, collectorB := PTX.MmaCollector.discard,
          bBuffer := 0, ashift := false, sparse := none, scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 20) (by kernel_rfl)

theorem code_533 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[533]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 940], srcs := [PTX.Opnd.reg 934, PTX.Opnd.imm 6] } } :=
  codeSlice_at shardCode_ok (i := 21) (by kernel_rfl)

theorem code_534 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[534]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 941],
          srcs := [PTX.Opnd.reg 898, PTX.Opnd.imm 4611756662049472518] } } :=
  codeSlice_at shardCode_ok (i := 22) (by kernel_rfl)

theorem code_535 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[535]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1010], srcs := [PTX.Opnd.reg 886, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 23) (by kernel_rfl)

theorem code_536 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[536]? = some
    { guard := none,
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.two, ws := false, kind := PTX.MmaKind.f16, d := 861,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 940), bdesc := PTX.Opnd.reg 941,
          idesc := PTX.Opnd.reg 862,
          mask := [PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863,
              PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863],
          enableD := PTX.Opnd.reg 1010, zeroColumnMask := none,
          collectorA := PTX.MmaCollector.discard, collectorB := PTX.MmaCollector.discard,
          bBuffer := 0, ashift := false, sparse := none, scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 24) (by kernel_rfl)

theorem code_537 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[537]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 864], srcs := [PTX.Opnd.reg 871, PTX.Opnd.imm 40] } } :=
  codeSlice_at shardCode_ok (i := 25) (by kernel_rfl)

theorem code_538 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[538]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 16, dsts := [some 44],
          srcs := [PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 26) (by kernel_rfl)

theorem code_539 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[539]? = some
    { guard := none,
      op := PTX.Op.tcCommit (PTX.CtaGroup.two) 864 0 (some (PTX.Opnd.reg 44)) } :=
  codeSlice_at shardCode_ok (i := 27) (by kernel_rfl)

theorem code_540 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[540]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 865], srcs := [PTX.Opnd.reg 871, PTX.Opnd.imm 16] } } :=
  codeSlice_at shardCode_ok (i := 28) (by kernel_rfl)

theorem code_541 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[541]? = some
    { guard := none,
      op := PTX.Op.mbarWait 1011 865 0 (PTX.Opnd.reg 885) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 29) (by kernel_rfl)

theorem code_542 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[542]? = some
    { guard := some (1011, false), op := PTX.Op.bra 544 true } :=
  codeSlice_at shardCode_ok (i := 30) (by kernel_rfl)

theorem code_543 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[543]? = some
    { guard := none, op := PTX.Op.bra 541 true } :=
  codeSlice_at shardCode_ok (i := 31) (by kernel_rfl)

theorem code_544 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[544]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 942], srcs := [PTX.Opnd.reg 934, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 32) (by kernel_rfl)

theorem code_545 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[545]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 943],
          srcs := [PTX.Opnd.reg 898, PTX.Opnd.imm 4611756662049473536] } } :=
  codeSlice_at shardCode_ok (i := 33) (by kernel_rfl)

theorem code_546 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[546]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1012], srcs := [PTX.Opnd.reg 886, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 34) (by kernel_rfl)

theorem code_547 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[547]? = some
    { guard := none,
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.two, ws := false, kind := PTX.MmaKind.f16, d := 861,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 942), bdesc := PTX.Opnd.reg 943,
          idesc := PTX.Opnd.reg 862,
          mask := [PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863,
              PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863],
          enableD := PTX.Opnd.reg 1012, zeroColumnMask := none,
          collectorA := PTX.MmaCollector.discard, collectorB := PTX.MmaCollector.discard,
          bBuffer := 0, ashift := false, sparse := none, scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 35) (by kernel_rfl)

theorem code_548 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[548]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 944], srcs := [PTX.Opnd.reg 934, PTX.Opnd.imm 2050] } } :=
  codeSlice_at shardCode_ok (i := 36) (by kernel_rfl)

theorem code_549 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[549]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 945],
          srcs := [PTX.Opnd.reg 898, PTX.Opnd.imm 4611756662049473538] } } :=
  codeSlice_at shardCode_ok (i := 37) (by kernel_rfl)

theorem code_550 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[550]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1013], srcs := [PTX.Opnd.reg 886, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 38) (by kernel_rfl)

theorem code_551 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[551]? = some
    { guard := none,
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.two, ws := false, kind := PTX.MmaKind.f16, d := 861,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 944), bdesc := PTX.Opnd.reg 945,
          idesc := PTX.Opnd.reg 862,
          mask := [PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863,
              PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863],
          enableD := PTX.Opnd.reg 1013, zeroColumnMask := none,
          collectorA := PTX.MmaCollector.discard, collectorB := PTX.MmaCollector.discard,
          bBuffer := 0, ashift := false, sparse := none, scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 39) (by kernel_rfl)

theorem code_552 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[552]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 946], srcs := [PTX.Opnd.reg 934, PTX.Opnd.imm 2052] } } :=
  codeSlice_at shardCode_ok (i := 40) (by kernel_rfl)

theorem code_553 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[553]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 947],
          srcs := [PTX.Opnd.reg 898, PTX.Opnd.imm 4611756662049473540] } } :=
  codeSlice_at shardCode_ok (i := 41) (by kernel_rfl)

theorem code_554 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[554]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1014], srcs := [PTX.Opnd.reg 886, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 42) (by kernel_rfl)

theorem code_555 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[555]? = some
    { guard := none,
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.two, ws := false, kind := PTX.MmaKind.f16, d := 861,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 946), bdesc := PTX.Opnd.reg 947,
          idesc := PTX.Opnd.reg 862,
          mask := [PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863,
              PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863],
          enableD := PTX.Opnd.reg 1014, zeroColumnMask := none,
          collectorA := PTX.MmaCollector.discard, collectorB := PTX.MmaCollector.discard,
          bBuffer := 0, ashift := false, sparse := none, scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 43) (by kernel_rfl)

theorem code_556 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[556]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 948], srcs := [PTX.Opnd.reg 934, PTX.Opnd.imm 2054] } } :=
  codeSlice_at shardCode_ok (i := 44) (by kernel_rfl)

theorem code_557 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[557]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 949],
          srcs := [PTX.Opnd.reg 898, PTX.Opnd.imm 4611756662049473542] } } :=
  codeSlice_at shardCode_ok (i := 45) (by kernel_rfl)

theorem code_558 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[558]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1015], srcs := [PTX.Opnd.reg 886, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 46) (by kernel_rfl)

theorem code_559 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[559]? = some
    { guard := none,
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.two, ws := false, kind := PTX.MmaKind.f16, d := 861,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 948), bdesc := PTX.Opnd.reg 949,
          idesc := PTX.Opnd.reg 862,
          mask := [PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863,
              PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863],
          enableD := PTX.Opnd.reg 1015, zeroColumnMask := none,
          collectorA := PTX.MmaCollector.discard, collectorB := PTX.MmaCollector.discard,
          bBuffer := 0, ashift := false, sparse := none, scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 47) (by kernel_rfl)

theorem code_560 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[560]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 866], srcs := [PTX.Opnd.reg 871, PTX.Opnd.imm 48] } } :=
  codeSlice_at shardCode_ok (i := 48) (by kernel_rfl)

theorem code_561 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[561]? = some
    { guard := none,
      op := PTX.Op.tcCommit (PTX.CtaGroup.two) 866 0 (some (PTX.Opnd.reg 44)) } :=
  codeSlice_at shardCode_ok (i := 49) (by kernel_rfl)

theorem code_562 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[562]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 867], srcs := [PTX.Opnd.reg 871, PTX.Opnd.imm 24] } } :=
  codeSlice_at shardCode_ok (i := 50) (by kernel_rfl)

theorem code_563 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[563]? = some
    { guard := none,
      op := PTX.Op.mbarWait 1016 867 0 (PTX.Opnd.reg 885) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 51) (by kernel_rfl)

theorem code_564 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[564]? = some
    { guard := some (1016, false), op := PTX.Op.bra 566 true } :=
  codeSlice_at shardCode_ok (i := 52) (by kernel_rfl)

theorem code_565 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[565]? = some
    { guard := none, op := PTX.Op.bra 563 true } :=
  codeSlice_at shardCode_ok (i := 53) (by kernel_rfl)

theorem code_566 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[566]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 950], srcs := [PTX.Opnd.reg 934, PTX.Opnd.imm 4096] } } :=
  codeSlice_at shardCode_ok (i := 54) (by kernel_rfl)

theorem code_567 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[567]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 951],
          srcs := [PTX.Opnd.reg 898, PTX.Opnd.imm 4611756662049474560] } } :=
  codeSlice_at shardCode_ok (i := 55) (by kernel_rfl)

theorem code_568 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[568]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1017], srcs := [PTX.Opnd.reg 886, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 56) (by kernel_rfl)

theorem code_569 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[569]? = some
    { guard := none,
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.two, ws := false, kind := PTX.MmaKind.f16, d := 861,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 950), bdesc := PTX.Opnd.reg 951,
          idesc := PTX.Opnd.reg 862,
          mask := [PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863,
              PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863],
          enableD := PTX.Opnd.reg 1017, zeroColumnMask := none,
          collectorA := PTX.MmaCollector.discard, collectorB := PTX.MmaCollector.discard,
          bBuffer := 0, ashift := false, sparse := none, scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 57) (by kernel_rfl)

theorem code_570 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[570]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 952], srcs := [PTX.Opnd.reg 934, PTX.Opnd.imm 4098] } } :=
  codeSlice_at shardCode_ok (i := 58) (by kernel_rfl)

theorem code_571 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[571]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 953],
          srcs := [PTX.Opnd.reg 898, PTX.Opnd.imm 4611756662049474562] } } :=
  codeSlice_at shardCode_ok (i := 59) (by kernel_rfl)

theorem code_572 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[572]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1018], srcs := [PTX.Opnd.reg 886, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 60) (by kernel_rfl)

theorem code_573 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[573]? = some
    { guard := none,
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.two, ws := false, kind := PTX.MmaKind.f16, d := 861,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 952), bdesc := PTX.Opnd.reg 953,
          idesc := PTX.Opnd.reg 862,
          mask := [PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863,
              PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863],
          enableD := PTX.Opnd.reg 1018, zeroColumnMask := none,
          collectorA := PTX.MmaCollector.discard, collectorB := PTX.MmaCollector.discard,
          bBuffer := 0, ashift := false, sparse := none, scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 61) (by kernel_rfl)

theorem code_574 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[574]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 954], srcs := [PTX.Opnd.reg 934, PTX.Opnd.imm 4100] } } :=
  codeSlice_at shardCode_ok (i := 62) (by kernel_rfl)

theorem code_575 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[575]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 955],
          srcs := [PTX.Opnd.reg 898, PTX.Opnd.imm 4611756662049474564] } } :=
  codeSlice_at shardCode_ok (i := 63) (by kernel_rfl)

theorem code_576 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[576]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1019], srcs := [PTX.Opnd.reg 886, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 64) (by kernel_rfl)

theorem code_577 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[577]? = some
    { guard := none,
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.two, ws := false, kind := PTX.MmaKind.f16, d := 861,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 954), bdesc := PTX.Opnd.reg 955,
          idesc := PTX.Opnd.reg 862,
          mask := [PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863,
              PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863],
          enableD := PTX.Opnd.reg 1019, zeroColumnMask := none,
          collectorA := PTX.MmaCollector.discard, collectorB := PTX.MmaCollector.discard,
          bBuffer := 0, ashift := false, sparse := none, scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 65) (by kernel_rfl)

theorem code_578 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[578]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 956], srcs := [PTX.Opnd.reg 934, PTX.Opnd.imm 4102] } } :=
  codeSlice_at shardCode_ok (i := 66) (by kernel_rfl)

theorem code_579 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[579]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 957],
          srcs := [PTX.Opnd.reg 898, PTX.Opnd.imm 4611756662049474566] } } :=
  codeSlice_at shardCode_ok (i := 67) (by kernel_rfl)

theorem code_580 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[580]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1020], srcs := [PTX.Opnd.reg 886, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 68) (by kernel_rfl)

theorem code_581 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[581]? = some
    { guard := none,
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.two, ws := false, kind := PTX.MmaKind.f16, d := 861,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 956), bdesc := PTX.Opnd.reg 957,
          idesc := PTX.Opnd.reg 862,
          mask := [PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863,
              PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863],
          enableD := PTX.Opnd.reg 1020, zeroColumnMask := none,
          collectorA := PTX.MmaCollector.discard, collectorB := PTX.MmaCollector.discard,
          bBuffer := 0, ashift := false, sparse := none, scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 69) (by kernel_rfl)

theorem code_582 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[582]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 868], srcs := [PTX.Opnd.reg 871, PTX.Opnd.imm 56] } } :=
  codeSlice_at shardCode_ok (i := 70) (by kernel_rfl)

theorem code_583 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[583]? = some
    { guard := none,
      op := PTX.Op.tcCommit (PTX.CtaGroup.two) 868 0 (some (PTX.Opnd.reg 44)) } :=
  codeSlice_at shardCode_ok (i := 71) (by kernel_rfl)

theorem code_584 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[584]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 869], srcs := [PTX.Opnd.reg 871, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 72) (by kernel_rfl)

theorem code_585 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[585]? = some
    { guard := none,
      op := PTX.Op.mbarWait 1021 869 0 (PTX.Opnd.reg 885) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 73) (by kernel_rfl)

theorem code_586 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[586]? = some
    { guard := some (1021, false), op := PTX.Op.bra 588 true } :=
  codeSlice_at shardCode_ok (i := 74) (by kernel_rfl)

theorem code_587 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[587]? = some
    { guard := none, op := PTX.Op.bra 585 true } :=
  codeSlice_at shardCode_ok (i := 75) (by kernel_rfl)

theorem code_588 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[588]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 958], srcs := [PTX.Opnd.reg 934, PTX.Opnd.imm 6144] } } :=
  codeSlice_at shardCode_ok (i := 76) (by kernel_rfl)

theorem code_589 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[589]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 959],
          srcs := [PTX.Opnd.reg 898, PTX.Opnd.imm 4611756662049475584] } } :=
  codeSlice_at shardCode_ok (i := 77) (by kernel_rfl)

theorem code_590 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[590]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1022], srcs := [PTX.Opnd.reg 886, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 78) (by kernel_rfl)

theorem code_591 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[591]? = some
    { guard := none,
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.two, ws := false, kind := PTX.MmaKind.f16, d := 861,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 958), bdesc := PTX.Opnd.reg 959,
          idesc := PTX.Opnd.reg 862,
          mask := [PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863,
              PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863],
          enableD := PTX.Opnd.reg 1022, zeroColumnMask := none,
          collectorA := PTX.MmaCollector.discard, collectorB := PTX.MmaCollector.discard,
          bBuffer := 0, ashift := false, sparse := none, scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 79) (by kernel_rfl)

theorem code_592 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[592]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 960], srcs := [PTX.Opnd.reg 934, PTX.Opnd.imm 6146] } } :=
  codeSlice_at shardCode_ok (i := 80) (by kernel_rfl)

theorem code_593 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[593]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 961],
          srcs := [PTX.Opnd.reg 898, PTX.Opnd.imm 4611756662049475586] } } :=
  codeSlice_at shardCode_ok (i := 81) (by kernel_rfl)

theorem code_594 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[594]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1023], srcs := [PTX.Opnd.reg 886, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 82) (by kernel_rfl)

theorem code_595 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[595]? = some
    { guard := none,
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.two, ws := false, kind := PTX.MmaKind.f16, d := 861,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 960), bdesc := PTX.Opnd.reg 961,
          idesc := PTX.Opnd.reg 862,
          mask := [PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863,
              PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863],
          enableD := PTX.Opnd.reg 1023, zeroColumnMask := none,
          collectorA := PTX.MmaCollector.discard, collectorB := PTX.MmaCollector.discard,
          bBuffer := 0, ashift := false, sparse := none, scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 83) (by kernel_rfl)

theorem code_596 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[596]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 962], srcs := [PTX.Opnd.reg 934, PTX.Opnd.imm 6148] } } :=
  codeSlice_at shardCode_ok (i := 84) (by kernel_rfl)

theorem code_597 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[597]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 963],
          srcs := [PTX.Opnd.reg 898, PTX.Opnd.imm 4611756662049475588] } } :=
  codeSlice_at shardCode_ok (i := 85) (by kernel_rfl)

theorem code_598 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[598]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1024], srcs := [PTX.Opnd.reg 886, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 86) (by kernel_rfl)

theorem code_599 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[599]? = some
    { guard := none,
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.two, ws := false, kind := PTX.MmaKind.f16, d := 861,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 962), bdesc := PTX.Opnd.reg 963,
          idesc := PTX.Opnd.reg 862,
          mask := [PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863,
              PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863],
          enableD := PTX.Opnd.reg 1024, zeroColumnMask := none,
          collectorA := PTX.MmaCollector.discard, collectorB := PTX.MmaCollector.discard,
          bBuffer := 0, ashift := false, sparse := none, scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 87) (by kernel_rfl)

theorem code_600 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[600]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 964], srcs := [PTX.Opnd.reg 934, PTX.Opnd.imm 6150] } } :=
  codeSlice_at shardCode_ok (i := 88) (by kernel_rfl)

theorem code_601 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[601]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 965],
          srcs := [PTX.Opnd.reg 898, PTX.Opnd.imm 4611756662049475590] } } :=
  codeSlice_at shardCode_ok (i := 89) (by kernel_rfl)

theorem code_602 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[602]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1025], srcs := [PTX.Opnd.reg 886, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 90) (by kernel_rfl)

theorem code_603 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[603]? = some
    { guard := none,
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.two, ws := false, kind := PTX.MmaKind.f16, d := 861,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 964), bdesc := PTX.Opnd.reg 965,
          idesc := PTX.Opnd.reg 862,
          mask := [PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863,
              PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863, PTX.Opnd.reg 863],
          enableD := PTX.Opnd.reg 1025, zeroColumnMask := none,
          collectorA := PTX.MmaCollector.discard, collectorB := PTX.MmaCollector.discard,
          bBuffer := 0, ashift := false, sparse := none, scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 91) (by kernel_rfl)

theorem code_604 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[604]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 870], srcs := [PTX.Opnd.reg 871, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 92) (by kernel_rfl)

theorem code_605 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[605]? = some
    { guard := none,
      op := PTX.Op.tcCommit (PTX.CtaGroup.two) 870 0 (some (PTX.Opnd.reg 44)) } :=
  codeSlice_at shardCode_ok (i := 93) (by kernel_rfl)

theorem code_606 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[606]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 885], srcs := [PTX.Opnd.reg 885, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 94) (by kernel_rfl)

theorem code_607 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[607]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 884], srcs := [PTX.Opnd.reg 884, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 95) (by kernel_rfl)

theorem code_608 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[608]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 40], srcs := [PTX.Opnd.reg 884, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 96) (by kernel_rfl)

theorem code_609 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[609]? = some
    { guard := some (40, false), op := PTX.Op.bra 517 false } :=
  codeSlice_at shardCode_ok (i := 97) (by kernel_rfl)

theorem code_610 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[610]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 16, dsts := [some 45],
          srcs := [PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 98) (by kernel_rfl)

theorem code_611 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[611]? = some
    { guard := none,
      op := PTX.Op.tcCommit (PTX.CtaGroup.two) 872 0 (some (PTX.Opnd.reg 45)) } :=
  codeSlice_at shardCode_ok (i := 99) (by kernel_rfl)

theorem code_612 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[612]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 882], srcs := [PTX.Opnd.reg 882, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 100) (by kernel_rfl)

theorem code_613 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[613]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 41], srcs := [PTX.Opnd.reg 852, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 101) (by kernel_rfl)

theorem code_614 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[614]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 883], srcs := [PTX.Opnd.reg 883, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 102) (by kernel_rfl)

theorem code_615 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[615]? = some
    { guard := some (41, false), op := PTX.Op.bra 1087 false } :=
  codeSlice_at shardCode_ok (i := 103) (by kernel_rfl)

theorem code_616 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[616]? = some
    { guard := none, op := PTX.Op.bra 491 true } :=
  codeSlice_at shardCode_ok (i := 104) (by kernel_rfl)

theorem code_617 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[617]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 7], srcs := [PTX.Opnd.reg 48, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 105) (by kernel_rfl)

theorem code_618 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[618]? = some
    { guard := some (7, false), op := PTX.Op.bra 1087 false } :=
  codeSlice_at shardCode_ok (i := 106) (by kernel_rfl)

theorem code_619 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[619]? = some
    { guard := none, op := PTX.Op.setMaxReg true 224 } :=
  codeSlice_at shardCode_ok (i := 107) (by kernel_rfl)

theorem code_620 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[620]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 93],
          srcs :=
            [PTX.Opnd.sreg { name := PTX.SRegName.ctaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 108) (by kernel_rfl)

theorem code_621 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[621]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 94], srcs := [PTX.Opnd.reg 93, PTX.Opnd.imm 6] } } :=
  codeSlice_at shardCode_ok (i := 109) (by kernel_rfl)

theorem code_622 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[622]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 95], srcs := [PTX.Opnd.reg 94, PTX.Opnd.imm 33554424] } } :=
  codeSlice_at shardCode_ok (i := 110) (by kernel_rfl)

theorem code_623 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[623]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 96], srcs := [PTX.Opnd.reg 93, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 111) (by kernel_rfl)

theorem code_624 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[624]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 97], srcs := [PTX.Opnd.reg 96, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 112) (by kernel_rfl)

theorem code_625 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[625]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 887], srcs := [PTX.Opnd.reg 95, PTX.Opnd.reg 97] } } :=
  codeSlice_at shardCode_ok (i := 113) (by kernel_rfl)

theorem code_626 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[626]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 98], srcs := [PTX.Opnd.reg 93, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 114) (by kernel_rfl)

theorem code_627 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[627]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 888], srcs := [PTX.Opnd.reg 98, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 115) (by kernel_rfl)

theorem code_628 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[628]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 99], srcs := [PTX.Opnd.reg 48, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 116) (by kernel_rfl)

theorem code_629 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[629]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 145], srcs := [PTX.Opnd.reg 99, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 117) (by kernel_rfl)

theorem code_630 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[630]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 100], srcs := [PTX.Opnd.reg 48, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 118) (by kernel_rfl)

theorem code_631 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[631]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 101], srcs := [PTX.Opnd.reg 47, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 119) (by kernel_rfl)

theorem code_632 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[632]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false, dsts := [some 53],
          srcs := [PTX.Opnd.reg 100, PTX.Opnd.reg 101] } } :=
  codeSlice_at shardCode_ok (i := 120) (by kernel_rfl)

theorem code_633 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[633]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 102], srcs := [PTX.Opnd.reg 99, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 121) (by kernel_rfl)

theorem code_634 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[634]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 103],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 122) (by kernel_rfl)

theorem code_635 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[635]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 104], srcs := [PTX.Opnd.reg 103, PTX.Opnd.reg 102] } } :=
  codeSlice_at shardCode_ok (i := 123) (by kernel_rfl)

theorem code_636 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[636]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 157], srcs := [PTX.Opnd.reg 104, PTX.Opnd.imm 72] } } :=
  codeSlice_at shardCode_ok (i := 124) (by kernel_rfl)

theorem code_637 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[637]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 105], srcs := [PTX.Opnd.reg 48, PTX.Opnd.imm 6] } } :=
  codeSlice_at shardCode_ok (i := 125) (by kernel_rfl)

theorem code_638 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[638]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 159], srcs := [PTX.Opnd.reg 105, PTX.Opnd.imm 256] } } :=
  codeSlice_at shardCode_ok (i := 126) (by kernel_rfl)

theorem code_639 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[639]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 176], srcs := [PTX.Opnd.reg 159, PTX.Opnd.imm 16] } } :=
  codeSlice_at shardCode_ok (i := 127) (by kernel_rfl)

theorem code_640 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[640]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 193], srcs := [PTX.Opnd.reg 159, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 128) (by kernel_rfl)

theorem code_641 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[641]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 210], srcs := [PTX.Opnd.reg 159, PTX.Opnd.imm 48] } } :=
  codeSlice_at shardCode_ok (i := 129) (by kernel_rfl)

theorem code_642 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[642]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 227], srcs := [PTX.Opnd.reg 159, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 130) (by kernel_rfl)

theorem code_643 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[643]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 244], srcs := [PTX.Opnd.reg 159, PTX.Opnd.imm 80] } } :=
  codeSlice_at shardCode_ok (i := 131) (by kernel_rfl)

theorem code_644 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[644]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 261], srcs := [PTX.Opnd.reg 159, PTX.Opnd.imm 96] } } :=
  codeSlice_at shardCode_ok (i := 132) (by kernel_rfl)

theorem code_645 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[645]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 278], srcs := [PTX.Opnd.reg 159, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 133) (by kernel_rfl)

theorem code_646 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[646]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 295], srcs := [PTX.Opnd.reg 159, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 134) (by kernel_rfl)

theorem code_647 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[647]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 312], srcs := [PTX.Opnd.reg 159, PTX.Opnd.imm 144] } } :=
  codeSlice_at shardCode_ok (i := 135) (by kernel_rfl)

theorem code_648 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[648]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 329], srcs := [PTX.Opnd.reg 159, PTX.Opnd.imm 160] } } :=
  codeSlice_at shardCode_ok (i := 136) (by kernel_rfl)

theorem code_649 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[649]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 346], srcs := [PTX.Opnd.reg 159, PTX.Opnd.imm 176] } } :=
  codeSlice_at shardCode_ok (i := 137) (by kernel_rfl)

theorem code_650 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[650]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 363], srcs := [PTX.Opnd.reg 159, PTX.Opnd.imm 192] } } :=
  codeSlice_at shardCode_ok (i := 138) (by kernel_rfl)

theorem code_651 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[651]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 380], srcs := [PTX.Opnd.reg 159, PTX.Opnd.imm 208] } } :=
  codeSlice_at shardCode_ok (i := 139) (by kernel_rfl)

theorem code_652 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[652]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 397], srcs := [PTX.Opnd.reg 159, PTX.Opnd.imm 224] } } :=
  codeSlice_at shardCode_ok (i := 140) (by kernel_rfl)

theorem code_653 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[653]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 414], srcs := [PTX.Opnd.reg 159, PTX.Opnd.imm 240] } } :=
  codeSlice_at shardCode_ok (i := 141) (by kernel_rfl)

theorem code_654 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[654]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 431], srcs := [PTX.Opnd.reg 104, PTX.Opnd.imm 88] } } :=
  codeSlice_at shardCode_ok (i := 142) (by kernel_rfl)

theorem code_655 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[655]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 435], srcs := [PTX.Opnd.reg 99, PTX.Opnd.imm 10] } } :=
  codeSlice_at shardCode_ok (i := 143) (by kernel_rfl)

theorem code_656 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[656]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 106], srcs := [PTX.Opnd.reg 48, PTX.Opnd.imm 11] } } :=
  codeSlice_at shardCode_ok (i := 144) (by kernel_rfl)

theorem code_657 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[657]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 107], srcs := [PTX.Opnd.reg 106, PTX.Opnd.imm 8192] } } :=
  codeSlice_at shardCode_ok (i := 145) (by kernel_rfl)

theorem code_658 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[658]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 108], srcs := [PTX.Opnd.reg 48, PTX.Opnd.imm 10] } } :=
  codeSlice_at shardCode_ok (i := 146) (by kernel_rfl)

theorem code_659 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[659]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 109], srcs := [PTX.Opnd.reg 108, PTX.Opnd.imm 3072] } } :=
  codeSlice_at shardCode_ok (i := 147) (by kernel_rfl)

theorem code_660 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[660]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 110], srcs := [PTX.Opnd.reg 47, PTX.Opnd.imm 5] } } :=
  codeSlice_at shardCode_ok (i := 148) (by kernel_rfl)

theorem code_661 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[661]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 111], srcs := [PTX.Opnd.reg 110, PTX.Opnd.imm 960] } } :=
  codeSlice_at shardCode_ok (i := 149) (by kernel_rfl)

theorem code_662 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[662]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 112], srcs := [PTX.Opnd.reg 109, PTX.Opnd.reg 111] } } :=
  codeSlice_at shardCode_ok (i := 150) (by kernel_rfl)

theorem code_663 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[663]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 113], srcs := [PTX.Opnd.reg 112, PTX.Opnd.reg 107] } } :=
  codeSlice_at shardCode_ok (i := 151) (by kernel_rfl)

theorem code_664 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[664]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 114], srcs := [PTX.Opnd.reg 110, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 152) (by kernel_rfl)

theorem code_665 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[665]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 115], srcs := [PTX.Opnd.reg 47, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 153) (by kernel_rfl)

theorem code_666 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[666]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 116], srcs := [PTX.Opnd.reg 115, PTX.Opnd.imm 24] } } :=
  codeSlice_at shardCode_ok (i := 154) (by kernel_rfl)

theorem code_667 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[667]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 117], srcs := [PTX.Opnd.reg 114, PTX.Opnd.reg 116] } } :=
  codeSlice_at shardCode_ok (i := 155) (by kernel_rfl)

theorem code_668 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[668]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 118], srcs := [PTX.Opnd.reg 113, PTX.Opnd.reg 117] } } :=
  codeSlice_at shardCode_ok (i := 156) (by kernel_rfl)

theorem code_669 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[669]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 119], srcs := [PTX.Opnd.reg 118, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 157) (by kernel_rfl)

theorem code_670 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[670]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 120], srcs := [PTX.Opnd.reg 103, PTX.Opnd.reg 119] } } :=
  codeSlice_at shardCode_ok (i := 158) (by kernel_rfl)

theorem code_671 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[671]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 573], srcs := [PTX.Opnd.reg 120, PTX.Opnd.imm 197632] } } :=
  codeSlice_at shardCode_ok (i := 159) (by kernel_rfl)

theorem code_672 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[672]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 121], srcs := [PTX.Opnd.reg 114, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 160) (by kernel_rfl)

theorem code_673 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[673]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 122], srcs := [PTX.Opnd.reg 121, PTX.Opnd.reg 116] } } :=
  codeSlice_at shardCode_ok (i := 161) (by kernel_rfl)

theorem code_674 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[674]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 123], srcs := [PTX.Opnd.reg 113, PTX.Opnd.reg 122] } } :=
  codeSlice_at shardCode_ok (i := 162) (by kernel_rfl)

theorem code_675 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[675]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 124], srcs := [PTX.Opnd.reg 123, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 163) (by kernel_rfl)

theorem code_676 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[676]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 125], srcs := [PTX.Opnd.reg 103, PTX.Opnd.reg 124] } } :=
  codeSlice_at shardCode_ok (i := 164) (by kernel_rfl)

theorem code_677 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[677]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 578], srcs := [PTX.Opnd.reg 125, PTX.Opnd.imm 197632] } } :=
  codeSlice_at shardCode_ok (i := 165) (by kernel_rfl)

theorem code_678 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[678]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 126], srcs := [PTX.Opnd.reg 114, PTX.Opnd.imm 16] } } :=
  codeSlice_at shardCode_ok (i := 166) (by kernel_rfl)

theorem code_679 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[679]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 127], srcs := [PTX.Opnd.reg 126, PTX.Opnd.reg 116] } } :=
  codeSlice_at shardCode_ok (i := 167) (by kernel_rfl)

theorem code_680 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[680]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 128], srcs := [PTX.Opnd.reg 113, PTX.Opnd.reg 127] } } :=
  codeSlice_at shardCode_ok (i := 168) (by kernel_rfl)

theorem code_681 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[681]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 129], srcs := [PTX.Opnd.reg 128, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 169) (by kernel_rfl)

theorem code_682 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[682]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 130], srcs := [PTX.Opnd.reg 103, PTX.Opnd.reg 129] } } :=
  codeSlice_at shardCode_ok (i := 170) (by kernel_rfl)

theorem code_683 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[683]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 583], srcs := [PTX.Opnd.reg 130, PTX.Opnd.imm 197632] } } :=
  codeSlice_at shardCode_ok (i := 171) (by kernel_rfl)

theorem code_684 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[684]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 131], srcs := [PTX.Opnd.reg 114, PTX.Opnd.imm 24] } } :=
  codeSlice_at shardCode_ok (i := 172) (by kernel_rfl)

theorem code_685 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[685]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 132], srcs := [PTX.Opnd.reg 131, PTX.Opnd.reg 116] } } :=
  codeSlice_at shardCode_ok (i := 173) (by kernel_rfl)

theorem code_686 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[686]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 133], srcs := [PTX.Opnd.reg 113, PTX.Opnd.reg 132] } } :=
  codeSlice_at shardCode_ok (i := 174) (by kernel_rfl)

theorem code_687 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[687]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 134], srcs := [PTX.Opnd.reg 133, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 175) (by kernel_rfl)

theorem code_688 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[688]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 135], srcs := [PTX.Opnd.reg 103, PTX.Opnd.reg 134] } } :=
  codeSlice_at shardCode_ok (i := 176) (by kernel_rfl)

theorem code_689 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[689]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 588], srcs := [PTX.Opnd.reg 135, PTX.Opnd.imm 197632] } } :=
  codeSlice_at shardCode_ok (i := 177) (by kernel_rfl)

theorem code_690 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[690]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 136], srcs := [PTX.Opnd.reg 48, PTX.Opnd.imm 5] } } :=
  codeSlice_at shardCode_ok (i := 178) (by kernel_rfl)

theorem code_691 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[691]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 54], srcs := [PTX.Opnd.reg 136, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 179) (by kernel_rfl)

theorem code_692 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[692]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 137], srcs := [PTX.Opnd.reg 48, PTX.Opnd.imm 12] } } :=
  codeSlice_at shardCode_ok (i := 180) (by kernel_rfl)

theorem code_693 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[693]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 138], srcs := [PTX.Opnd.reg 137, PTX.Opnd.imm 16384] } } :=
  codeSlice_at shardCode_ok (i := 181) (by kernel_rfl)

theorem code_694 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[694]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 139], srcs := [PTX.Opnd.reg 103, PTX.Opnd.reg 138] } } :=
  codeSlice_at shardCode_ok (i := 182) (by kernel_rfl)

theorem code_695 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[695]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 596], srcs := [PTX.Opnd.reg 139, PTX.Opnd.imm 197632] } } :=
  codeSlice_at shardCode_ok (i := 183) (by kernel_rfl)

theorem code_696 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[696]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 601], srcs := [PTX.Opnd.reg 120, PTX.Opnd.imm 205824] } } :=
  codeSlice_at shardCode_ok (i := 184) (by kernel_rfl)

theorem code_697 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[697]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 606], srcs := [PTX.Opnd.reg 125, PTX.Opnd.imm 205824] } } :=
  codeSlice_at shardCode_ok (i := 185) (by kernel_rfl)

theorem code_698 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[698]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 611], srcs := [PTX.Opnd.reg 130, PTX.Opnd.imm 205824] } } :=
  codeSlice_at shardCode_ok (i := 186) (by kernel_rfl)

theorem code_699 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[699]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 616], srcs := [PTX.Opnd.reg 135, PTX.Opnd.imm 205824] } } :=
  codeSlice_at shardCode_ok (i := 187) (by kernel_rfl)

theorem code_700 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[700]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 624], srcs := [PTX.Opnd.reg 139, PTX.Opnd.imm 205824] } } :=
  codeSlice_at shardCode_ok (i := 188) (by kernel_rfl)

theorem code_701 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[701]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 889],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 189) (by kernel_rfl)

theorem code_702 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[702]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 890],
          srcs := [PTX.Opnd.reg 889] } } :=
  codeSlice_at shardCode_ok (i := 190) (by kernel_rfl)

theorem code_703 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[703]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 8], srcs := [PTX.Opnd.reg 53, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 191) (by kernel_rfl)

theorem code_704 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[704]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 146],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 192) (by kernel_rfl)

theorem code_705 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[705]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 140], srcs := [PTX.Opnd.reg 146, PTX.Opnd.imm 104] } } :=
  codeSlice_at shardCode_ok (i := 193) (by kernel_rfl)

theorem code_706 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[706]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 141],
          srcs := [PTX.Opnd.imm 10000000] } } :=
  codeSlice_at shardCode_ok (i := 194) (by kernel_rfl)

theorem code_707 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[707]? = some
    { guard := none,
      op := PTX.Op.mbarWait 1026 140 0 (PTX.Opnd.reg 889) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 195) (by kernel_rfl)

theorem code_708 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[708]? = some
    { guard := some (1026, false), op := PTX.Op.bra 710 true } :=
  codeSlice_at shardCode_ok (i := 196) (by kernel_rfl)

theorem code_709 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[709]? = some
    { guard := none, op := PTX.Op.bra 707 true } :=
  codeSlice_at shardCode_ok (i := 197) (by kernel_rfl)

theorem code_710 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[710]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 142], srcs := [PTX.Opnd.reg 146, PTX.Opnd.imm 144] } } :=
  codeSlice_at shardCode_ok (i := 198) (by kernel_rfl)

theorem code_711 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[711]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.acquire, scope := some (PTX.MbarScope.cta),
          elem := PTX.DType.int (PTX.IType.b) 128, vec := 1, ext := PTX.MemExt.same, nc := false,
          noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 142 32, off := 0 }, dsts := [some 968], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 199) (by kernel_rfl)

theorem code_712 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[712]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 128,
          dsts := [some 905, some 906], srcs := [PTX.Opnd.reg 968] } } :=
  codeSlice_at shardCode_ok (i := 200) (by kernel_rfl)

theorem code_713 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[713]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 128, dsts := [some 969],
          srcs := [PTX.Opnd.reg 905, PTX.Opnd.reg 906] } } :=
  codeSlice_at shardCode_ok (i := 201) (by kernel_rfl)

theorem code_714 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[714]? = some
    { guard := none,
      op := PTX.Op.clcQuery (PTX.ClcQuery.isCanceled) 1027 (PTX.Opnd.reg 969) } :=
  codeSlice_at shardCode_ok (i := 202) (by kernel_rfl)

theorem code_715 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[715]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 144],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 1027] } } :=
  codeSlice_at shardCode_ok (i := 203) (by kernel_rfl)

theorem code_716 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[716]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 143],
          srcs := [PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 204) (by kernel_rfl)

theorem code_717 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[717]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1028], srcs := [PTX.Opnd.reg 144, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 205) (by kernel_rfl)

theorem code_718 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[718]? = some
    { guard := some (1028, false),
      op := PTX.Op.clcQuery (PTX.ClcQuery.first (PTX.ClcDim.x)) 143 (PTX.Opnd.reg 969) } :=
  codeSlice_at shardCode_ok (i := 206) (by kernel_rfl)

theorem code_719 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[719]? = some
    { guard := none,
      op := PTX.Op.fence (PTX.FenceInstr.proxy
          (PTX.ProxyFence.async (some (PTX.StateSpace.shared (PTX.SharedWindow.cta)))) none
          none) } :=
  codeSlice_at shardCode_ok (i := 207) (by kernel_rfl)

theorem code_720 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[720]? = some
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.reg 145) (PTX.Opnd.imm 128) true } :=
  codeSlice_at shardCode_ok (i := 208) (by kernel_rfl)

theorem code_721 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[721]? = some
    { guard := some (8, false), op := PTX.Op.bra 729 false } :=
  codeSlice_at shardCode_ok (i := 209) (by kernel_rfl)

theorem code_722 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[722]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 151],
          srcs := [PTX.Opnd.sharedSym 0] } } :=
  codeSlice_at shardCode_ok (i := 210) (by kernel_rfl)

theorem code_723 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[723]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 147], srcs := [PTX.Opnd.reg 151, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 211) (by kernel_rfl)

theorem code_724 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[724]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 148],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 212) (by kernel_rfl)

theorem code_725 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[725]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.mapa false 32 149 (PTX.Opnd.reg 147) (PTX.Opnd.reg 148)) } :=
  codeSlice_at shardCode_ok (i := 213) (by kernel_rfl)

theorem code_726 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[726]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 150],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 214) (by kernel_rfl)

theorem code_727 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[727]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1029], srcs := [PTX.Opnd.reg 150, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 215) (by kernel_rfl)

theorem code_728 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[728]? = some
    { guard := some (1029, false),
      op := PTX.Op.mbarArrive 149 0 (PTX.Opnd.imm 0) (PTX.Opnd.imm 1) true true (PTX.MbarScope.cta)
        none } :=
  codeSlice_at shardCode_ok (i := 216) (by kernel_rfl)

theorem code_729 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[729]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 9], srcs := [PTX.Opnd.reg 143, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 217) (by kernel_rfl)

theorem code_730 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[730]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 891],
          srcs := [PTX.Opnd.reg 888] } } :=
  codeSlice_at shardCode_ok (i := 218) (by kernel_rfl)

theorem code_731 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[731]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 892],
          srcs := [PTX.Opnd.reg 887] } } :=
  codeSlice_at shardCode_ok (i := 219) (by kernel_rfl)

theorem code_732 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[732]? = some
    { guard := some (9, false), op := PTX.Op.bra 744 false } :=
  codeSlice_at shardCode_ok (i := 220) (by kernel_rfl)

theorem code_733 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[733]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 10], srcs := [PTX.Opnd.reg 143, PTX.Opnd.imm 1023] } } :=
  codeSlice_at shardCode_ok (i := 221) (by kernel_rfl)

theorem code_734 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[734]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 891],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 222) (by kernel_rfl)

theorem code_735 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[735]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 892],
          srcs := [PTX.Opnd.reg 891] } } :=
  codeSlice_at shardCode_ok (i := 223) (by kernel_rfl)

theorem code_736 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[736]? = some
    { guard := some (10, false), op := PTX.Op.bra 744 false } :=
  codeSlice_at shardCode_ok (i := 224) (by kernel_rfl)

theorem code_737 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[737]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 152], srcs := [PTX.Opnd.reg 143, PTX.Opnd.imm 6] } } :=
  codeSlice_at shardCode_ok (i := 225) (by kernel_rfl)

theorem code_738 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[738]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 153], srcs := [PTX.Opnd.reg 152, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 226) (by kernel_rfl)

theorem code_739 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[739]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 154], srcs := [PTX.Opnd.reg 143, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 227) (by kernel_rfl)

theorem code_740 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[740]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 155], srcs := [PTX.Opnd.reg 154, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 228) (by kernel_rfl)

theorem code_741 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[741]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 892], srcs := [PTX.Opnd.reg 153, PTX.Opnd.reg 155] } } :=
  codeSlice_at shardCode_ok (i := 229) (by kernel_rfl)

theorem code_742 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[742]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 156], srcs := [PTX.Opnd.reg 143, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 230) (by kernel_rfl)

theorem code_743 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[743]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 891], srcs := [PTX.Opnd.reg 156, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 231) (by kernel_rfl)

theorem code_744 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[744]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 11], srcs := [PTX.Opnd.reg 53, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 232) (by kernel_rfl)

theorem code_745 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[745]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 158],
          srcs := [PTX.Opnd.imm 10000000] } } :=
  codeSlice_at shardCode_ok (i := 233) (by kernel_rfl)

theorem code_746 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[746]? = some
    { guard := none,
      op := PTX.Op.mbarWait 1030 157 0 (PTX.Opnd.reg 890) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 234) (by kernel_rfl)

theorem code_747 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[747]? = some
    { guard := some (1030, false), op := PTX.Op.bra 749 true } :=
  codeSlice_at shardCode_ok (i := 235) (by kernel_rfl)

theorem code_748 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[748]? = some
    { guard := none, op := PTX.Op.bra 746 true } :=
  codeSlice_at shardCode_ok (i := 236) (by kernel_rfl)

theorem code_749 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[749]? = some
    { guard := none,
      op := PTX.Op.tcLd [161, 160, 163, 162, 165, 164, 167, 166, 169, 168, 171, 170, 173, 172, 175,
          174] 159 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 237) (by kernel_rfl)

theorem code_750 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[750]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 238) (by kernel_rfl)

theorem code_751 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[751]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 436, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 160, PTX.Opnd.reg 161] } } :=
  codeSlice_at shardCode_ok (i := 239) (by kernel_rfl)

theorem code_752 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[752]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 437, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 162, PTX.Opnd.reg 163] } } :=
  codeSlice_at shardCode_ok (i := 240) (by kernel_rfl)

theorem code_753 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[753]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 438, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 164, PTX.Opnd.reg 165] } } :=
  codeSlice_at shardCode_ok (i := 241) (by kernel_rfl)

theorem code_754 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[754]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 439, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 166, PTX.Opnd.reg 167] } } :=
  codeSlice_at shardCode_ok (i := 242) (by kernel_rfl)

theorem code_755 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[755]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 440, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 168, PTX.Opnd.reg 169] } } :=
  codeSlice_at shardCode_ok (i := 243) (by kernel_rfl)

theorem code_756 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[756]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 441, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 170, PTX.Opnd.reg 171] } } :=
  codeSlice_at shardCode_ok (i := 244) (by kernel_rfl)

theorem code_757 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[757]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 442, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 172, PTX.Opnd.reg 173] } } :=
  codeSlice_at shardCode_ok (i := 245) (by kernel_rfl)

theorem code_758 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[758]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 443, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 174, PTX.Opnd.reg 175] } } :=
  codeSlice_at shardCode_ok (i := 246) (by kernel_rfl)

theorem code_759 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[759]? = some
    { guard := none,
      op := PTX.Op.tcLd [178, 177, 180, 179, 182, 181, 184, 183, 186, 185, 188, 187, 190, 189, 192,
          191] 176 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 247) (by kernel_rfl)

theorem code_760 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[760]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 248) (by kernel_rfl)

theorem code_761 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[761]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 444, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 177, PTX.Opnd.reg 178] } } :=
  codeSlice_at shardCode_ok (i := 249) (by kernel_rfl)

theorem code_762 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[762]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 445, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 179, PTX.Opnd.reg 180] } } :=
  codeSlice_at shardCode_ok (i := 250) (by kernel_rfl)

theorem code_763 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[763]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 446, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 181, PTX.Opnd.reg 182] } } :=
  codeSlice_at shardCode_ok (i := 251) (by kernel_rfl)

theorem code_764 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[764]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 447, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 183, PTX.Opnd.reg 184] } } :=
  codeSlice_at shardCode_ok (i := 252) (by kernel_rfl)

theorem code_765 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[765]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 448, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 185, PTX.Opnd.reg 186] } } :=
  codeSlice_at shardCode_ok (i := 253) (by kernel_rfl)

theorem code_766 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[766]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 449, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 187, PTX.Opnd.reg 188] } } :=
  codeSlice_at shardCode_ok (i := 254) (by kernel_rfl)

theorem code_767 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[767]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 450, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 189, PTX.Opnd.reg 190] } } :=
  codeSlice_at shardCode_ok (i := 255) (by kernel_rfl)

theorem code_768 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[768]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 451, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 191, PTX.Opnd.reg 192] } } :=
  codeSlice_at shardCode_ok (i := 256) (by kernel_rfl)

theorem code_769 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[769]? = some
    { guard := none,
      op := PTX.Op.tcLd [195, 194, 197, 196, 199, 198, 201, 200, 203, 202, 205, 204, 207, 206, 209,
          208] 193 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 257) (by kernel_rfl)

theorem code_770 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[770]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 258) (by kernel_rfl)

theorem code_771 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[771]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 458, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 194, PTX.Opnd.reg 195] } } :=
  codeSlice_at shardCode_ok (i := 259) (by kernel_rfl)

theorem code_772 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[772]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 459, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 196, PTX.Opnd.reg 197] } } :=
  codeSlice_at shardCode_ok (i := 260) (by kernel_rfl)

theorem code_773 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[773]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 460, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 198, PTX.Opnd.reg 199] } } :=
  codeSlice_at shardCode_ok (i := 261) (by kernel_rfl)

theorem code_774 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[774]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 461, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 200, PTX.Opnd.reg 201] } } :=
  codeSlice_at shardCode_ok (i := 262) (by kernel_rfl)

theorem code_775 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[775]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 462, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 202, PTX.Opnd.reg 203] } } :=
  codeSlice_at shardCode_ok (i := 263) (by kernel_rfl)

theorem code_776 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[776]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 463, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 204, PTX.Opnd.reg 205] } } :=
  codeSlice_at shardCode_ok (i := 264) (by kernel_rfl)

theorem code_777 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[777]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 464, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 206, PTX.Opnd.reg 207] } } :=
  codeSlice_at shardCode_ok (i := 265) (by kernel_rfl)

theorem code_778 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[778]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 465, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 208, PTX.Opnd.reg 209] } } :=
  codeSlice_at shardCode_ok (i := 266) (by kernel_rfl)

theorem code_779 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[779]? = some
    { guard := none,
      op := PTX.Op.tcLd [212, 211, 214, 213, 216, 215, 218, 217, 220, 219, 222, 221, 224, 223, 226,
          225] 210 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 267) (by kernel_rfl)

theorem code_780 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[780]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 268) (by kernel_rfl)

theorem code_781 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[781]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 466, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 211, PTX.Opnd.reg 212] } } :=
  codeSlice_at shardCode_ok (i := 269) (by kernel_rfl)

theorem code_782 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[782]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 467, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 213, PTX.Opnd.reg 214] } } :=
  codeSlice_at shardCode_ok (i := 270) (by kernel_rfl)

theorem code_783 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[783]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 468, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 215, PTX.Opnd.reg 216] } } :=
  codeSlice_at shardCode_ok (i := 271) (by kernel_rfl)

theorem code_784 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[784]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 469, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 217, PTX.Opnd.reg 218] } } :=
  codeSlice_at shardCode_ok (i := 272) (by kernel_rfl)

theorem code_785 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[785]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 470, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 219, PTX.Opnd.reg 220] } } :=
  codeSlice_at shardCode_ok (i := 273) (by kernel_rfl)

theorem code_786 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[786]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 471, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 221, PTX.Opnd.reg 222] } } :=
  codeSlice_at shardCode_ok (i := 274) (by kernel_rfl)

theorem code_787 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[787]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 472, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 223, PTX.Opnd.reg 224] } } :=
  codeSlice_at shardCode_ok (i := 275) (by kernel_rfl)

theorem code_788 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[788]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 473, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 225, PTX.Opnd.reg 226] } } :=
  codeSlice_at shardCode_ok (i := 276) (by kernel_rfl)

theorem code_789 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[789]? = some
    { guard := none,
      op := PTX.Op.tcLd [229, 228, 231, 230, 233, 232, 235, 234, 237, 236, 239, 238, 241, 240, 243,
          242] 227 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 277) (by kernel_rfl)

theorem code_790 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[790]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 278) (by kernel_rfl)

theorem code_791 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[791]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 481, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 228, PTX.Opnd.reg 229] } } :=
  codeSlice_at shardCode_ok (i := 279) (by kernel_rfl)

theorem code_792 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[792]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 482, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 230, PTX.Opnd.reg 231] } } :=
  codeSlice_at shardCode_ok (i := 280) (by kernel_rfl)

theorem code_793 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[793]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 483, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 232, PTX.Opnd.reg 233] } } :=
  codeSlice_at shardCode_ok (i := 281) (by kernel_rfl)

theorem code_794 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[794]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 484, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 234, PTX.Opnd.reg 235] } } :=
  codeSlice_at shardCode_ok (i := 282) (by kernel_rfl)

theorem code_795 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[795]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 485, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 236, PTX.Opnd.reg 237] } } :=
  codeSlice_at shardCode_ok (i := 283) (by kernel_rfl)

theorem code_796 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[796]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 486, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 238, PTX.Opnd.reg 239] } } :=
  codeSlice_at shardCode_ok (i := 284) (by kernel_rfl)

theorem code_797 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[797]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 487, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 240, PTX.Opnd.reg 241] } } :=
  codeSlice_at shardCode_ok (i := 285) (by kernel_rfl)

theorem code_798 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[798]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 488, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 242, PTX.Opnd.reg 243] } } :=
  codeSlice_at shardCode_ok (i := 286) (by kernel_rfl)

theorem code_799 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[799]? = some
    { guard := none,
      op := PTX.Op.tcLd [246, 245, 248, 247, 250, 249, 252, 251, 254, 253, 256, 255, 258, 257, 260,
          259] 244 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 287) (by kernel_rfl)

theorem code_800 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[800]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 288) (by kernel_rfl)

theorem code_801 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[801]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 489, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 245, PTX.Opnd.reg 246] } } :=
  codeSlice_at shardCode_ok (i := 289) (by kernel_rfl)

theorem code_802 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[802]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 490, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 247, PTX.Opnd.reg 248] } } :=
  codeSlice_at shardCode_ok (i := 290) (by kernel_rfl)

theorem code_803 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[803]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 491, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 249, PTX.Opnd.reg 250] } } :=
  codeSlice_at shardCode_ok (i := 291) (by kernel_rfl)

theorem code_804 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[804]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 492, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 251, PTX.Opnd.reg 252] } } :=
  codeSlice_at shardCode_ok (i := 292) (by kernel_rfl)

theorem code_805 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[805]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 493, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 253, PTX.Opnd.reg 254] } } :=
  codeSlice_at shardCode_ok (i := 293) (by kernel_rfl)

theorem code_806 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[806]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 494, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 255, PTX.Opnd.reg 256] } } :=
  codeSlice_at shardCode_ok (i := 294) (by kernel_rfl)

theorem code_807 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[807]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 495, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 257, PTX.Opnd.reg 258] } } :=
  codeSlice_at shardCode_ok (i := 295) (by kernel_rfl)

theorem code_808 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[808]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 496, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 259, PTX.Opnd.reg 260] } } :=
  codeSlice_at shardCode_ok (i := 296) (by kernel_rfl)

theorem code_809 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[809]? = some
    { guard := none,
      op := PTX.Op.tcLd [263, 262, 265, 264, 267, 266, 269, 268, 271, 270, 273, 272, 275, 274, 277,
          276] 261 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 297) (by kernel_rfl)

theorem code_810 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[810]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 298) (by kernel_rfl)

theorem code_811 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[811]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 504, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 262, PTX.Opnd.reg 263] } } :=
  codeSlice_at shardCode_ok (i := 299) (by kernel_rfl)

theorem code_812 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[812]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 505, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 264, PTX.Opnd.reg 265] } } :=
  codeSlice_at shardCode_ok (i := 300) (by kernel_rfl)

theorem code_813 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[813]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 506, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 266, PTX.Opnd.reg 267] } } :=
  codeSlice_at shardCode_ok (i := 301) (by kernel_rfl)

theorem code_814 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[814]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 507, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 268, PTX.Opnd.reg 269] } } :=
  codeSlice_at shardCode_ok (i := 302) (by kernel_rfl)

theorem code_815 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[815]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 508, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 270, PTX.Opnd.reg 271] } } :=
  codeSlice_at shardCode_ok (i := 303) (by kernel_rfl)

theorem code_816 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[816]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 509, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 272, PTX.Opnd.reg 273] } } :=
  codeSlice_at shardCode_ok (i := 304) (by kernel_rfl)

theorem code_817 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[817]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 510, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 274, PTX.Opnd.reg 275] } } :=
  codeSlice_at shardCode_ok (i := 305) (by kernel_rfl)

theorem code_818 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[818]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 511, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 276, PTX.Opnd.reg 277] } } :=
  codeSlice_at shardCode_ok (i := 306) (by kernel_rfl)

theorem code_819 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[819]? = some
    { guard := none,
      op := PTX.Op.tcLd [280, 279, 282, 281, 284, 283, 286, 285, 288, 287, 290, 289, 292, 291, 294,
          293] 278 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 307) (by kernel_rfl)

theorem code_820 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[820]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 308) (by kernel_rfl)

theorem code_821 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[821]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 512, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 279, PTX.Opnd.reg 280] } } :=
  codeSlice_at shardCode_ok (i := 309) (by kernel_rfl)

theorem code_822 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[822]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 513, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 281, PTX.Opnd.reg 282] } } :=
  codeSlice_at shardCode_ok (i := 310) (by kernel_rfl)

theorem code_823 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[823]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 514, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 283, PTX.Opnd.reg 284] } } :=
  codeSlice_at shardCode_ok (i := 311) (by kernel_rfl)

theorem code_824 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[824]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 515, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 285, PTX.Opnd.reg 286] } } :=
  codeSlice_at shardCode_ok (i := 312) (by kernel_rfl)

theorem code_825 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[825]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 516, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 287, PTX.Opnd.reg 288] } } :=
  codeSlice_at shardCode_ok (i := 313) (by kernel_rfl)

theorem code_826 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[826]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 517, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 289, PTX.Opnd.reg 290] } } :=
  codeSlice_at shardCode_ok (i := 314) (by kernel_rfl)

theorem code_827 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[827]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 518, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 291, PTX.Opnd.reg 292] } } :=
  codeSlice_at shardCode_ok (i := 315) (by kernel_rfl)

theorem code_828 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[828]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 519, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 293, PTX.Opnd.reg 294] } } :=
  codeSlice_at shardCode_ok (i := 316) (by kernel_rfl)

theorem code_829 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[829]? = some
    { guard := none,
      op := PTX.Op.tcLd [297, 296, 299, 298, 301, 300, 303, 302, 305, 304, 307, 306, 309, 308, 311,
          310] 295 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 317) (by kernel_rfl)

theorem code_830 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[830]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 318) (by kernel_rfl)

theorem code_831 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[831]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 527, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 296, PTX.Opnd.reg 297] } } :=
  codeSlice_at shardCode_ok (i := 319) (by kernel_rfl)

theorem code_832 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[832]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 528, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 298, PTX.Opnd.reg 299] } } :=
  codeSlice_at shardCode_ok (i := 320) (by kernel_rfl)

theorem code_833 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[833]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 529, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 300, PTX.Opnd.reg 301] } } :=
  codeSlice_at shardCode_ok (i := 321) (by kernel_rfl)

theorem code_834 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[834]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 530, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 302, PTX.Opnd.reg 303] } } :=
  codeSlice_at shardCode_ok (i := 322) (by kernel_rfl)

theorem code_835 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[835]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 531, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 304, PTX.Opnd.reg 305] } } :=
  codeSlice_at shardCode_ok (i := 323) (by kernel_rfl)

theorem code_836 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[836]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 532, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 306, PTX.Opnd.reg 307] } } :=
  codeSlice_at shardCode_ok (i := 324) (by kernel_rfl)

theorem code_837 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[837]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 533, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 308, PTX.Opnd.reg 309] } } :=
  codeSlice_at shardCode_ok (i := 325) (by kernel_rfl)

theorem code_838 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[838]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 534, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 310, PTX.Opnd.reg 311] } } :=
  codeSlice_at shardCode_ok (i := 326) (by kernel_rfl)

theorem code_839 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[839]? = some
    { guard := none,
      op := PTX.Op.tcLd [314, 313, 316, 315, 318, 317, 320, 319, 322, 321, 324, 323, 326, 325, 328,
          327] 312 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 327) (by kernel_rfl)

theorem code_840 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[840]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 328) (by kernel_rfl)

theorem code_841 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[841]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 535, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 313, PTX.Opnd.reg 314] } } :=
  codeSlice_at shardCode_ok (i := 329) (by kernel_rfl)

theorem code_842 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[842]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 536, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 315, PTX.Opnd.reg 316] } } :=
  codeSlice_at shardCode_ok (i := 330) (by kernel_rfl)

theorem code_843 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[843]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 537, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 317, PTX.Opnd.reg 318] } } :=
  codeSlice_at shardCode_ok (i := 331) (by kernel_rfl)

theorem code_844 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[844]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 538, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 319, PTX.Opnd.reg 320] } } :=
  codeSlice_at shardCode_ok (i := 332) (by kernel_rfl)

theorem code_845 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[845]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 539, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 321, PTX.Opnd.reg 322] } } :=
  codeSlice_at shardCode_ok (i := 333) (by kernel_rfl)

theorem code_846 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[846]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 540, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 323, PTX.Opnd.reg 324] } } :=
  codeSlice_at shardCode_ok (i := 334) (by kernel_rfl)

theorem code_847 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[847]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 541, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 325, PTX.Opnd.reg 326] } } :=
  codeSlice_at shardCode_ok (i := 335) (by kernel_rfl)

theorem code_848 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[848]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 542, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 327, PTX.Opnd.reg 328] } } :=
  codeSlice_at shardCode_ok (i := 336) (by kernel_rfl)

theorem code_849 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[849]? = some
    { guard := none,
      op := PTX.Op.tcLd [331, 330, 333, 332, 335, 334, 337, 336, 339, 338, 341, 340, 343, 342, 345,
          344] 329 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 337) (by kernel_rfl)

theorem code_850 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[850]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 338) (by kernel_rfl)

theorem code_851 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[851]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 550, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 330, PTX.Opnd.reg 331] } } :=
  codeSlice_at shardCode_ok (i := 339) (by kernel_rfl)

theorem code_852 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[852]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 551, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 332, PTX.Opnd.reg 333] } } :=
  codeSlice_at shardCode_ok (i := 340) (by kernel_rfl)

theorem code_853 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[853]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 552, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 334, PTX.Opnd.reg 335] } } :=
  codeSlice_at shardCode_ok (i := 341) (by kernel_rfl)

theorem code_854 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[854]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 553, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 336, PTX.Opnd.reg 337] } } :=
  codeSlice_at shardCode_ok (i := 342) (by kernel_rfl)

theorem code_855 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[855]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 554, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 338, PTX.Opnd.reg 339] } } :=
  codeSlice_at shardCode_ok (i := 343) (by kernel_rfl)

theorem code_856 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[856]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 555, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 340, PTX.Opnd.reg 341] } } :=
  codeSlice_at shardCode_ok (i := 344) (by kernel_rfl)

theorem code_857 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[857]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 556, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 342, PTX.Opnd.reg 343] } } :=
  codeSlice_at shardCode_ok (i := 345) (by kernel_rfl)

theorem code_858 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[858]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 557, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 344, PTX.Opnd.reg 345] } } :=
  codeSlice_at shardCode_ok (i := 346) (by kernel_rfl)

theorem code_859 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[859]? = some
    { guard := none,
      op := PTX.Op.tcLd [348, 347, 350, 349, 352, 351, 354, 353, 356, 355, 358, 357, 360, 359, 362,
          361] 346 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 347) (by kernel_rfl)

theorem code_860 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[860]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 348) (by kernel_rfl)

theorem code_861 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[861]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 558, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 347, PTX.Opnd.reg 348] } } :=
  codeSlice_at shardCode_ok (i := 349) (by kernel_rfl)

theorem code_862 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[862]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 559, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 349, PTX.Opnd.reg 350] } } :=
  codeSlice_at shardCode_ok (i := 350) (by kernel_rfl)

theorem code_863 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[863]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 560, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 351, PTX.Opnd.reg 352] } } :=
  codeSlice_at shardCode_ok (i := 351) (by kernel_rfl)

theorem code_864 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[864]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 561, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 353, PTX.Opnd.reg 354] } } :=
  codeSlice_at shardCode_ok (i := 352) (by kernel_rfl)

theorem code_865 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[865]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 562, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 355, PTX.Opnd.reg 356] } } :=
  codeSlice_at shardCode_ok (i := 353) (by kernel_rfl)

theorem code_866 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[866]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 563, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 357, PTX.Opnd.reg 358] } } :=
  codeSlice_at shardCode_ok (i := 354) (by kernel_rfl)

theorem code_867 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[867]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 564, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 359, PTX.Opnd.reg 360] } } :=
  codeSlice_at shardCode_ok (i := 355) (by kernel_rfl)

theorem code_868 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[868]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 565, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 361, PTX.Opnd.reg 362] } } :=
  codeSlice_at shardCode_ok (i := 356) (by kernel_rfl)

theorem code_869 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[869]? = some
    { guard := none,
      op := PTX.Op.tcLd [365, 364, 367, 366, 369, 368, 371, 370, 373, 372, 375, 374, 377, 376, 379,
          378] 363 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 357) (by kernel_rfl)

theorem code_870 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[870]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 358) (by kernel_rfl)

theorem code_871 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[871]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 574, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 364, PTX.Opnd.reg 365] } } :=
  codeSlice_at shardCode_ok (i := 359) (by kernel_rfl)

theorem code_872 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[872]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 575, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 366, PTX.Opnd.reg 367] } } :=
  codeSlice_at shardCode_ok (i := 360) (by kernel_rfl)

theorem code_873 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[873]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 576, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 368, PTX.Opnd.reg 369] } } :=
  codeSlice_at shardCode_ok (i := 361) (by kernel_rfl)

theorem code_874 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[874]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 577, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 370, PTX.Opnd.reg 371] } } :=
  codeSlice_at shardCode_ok (i := 362) (by kernel_rfl)

theorem code_875 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[875]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 579, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 372, PTX.Opnd.reg 373] } } :=
  codeSlice_at shardCode_ok (i := 363) (by kernel_rfl)

theorem code_876 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[876]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 580, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 374, PTX.Opnd.reg 375] } } :=
  codeSlice_at shardCode_ok (i := 364) (by kernel_rfl)

theorem code_877 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[877]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 581, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 376, PTX.Opnd.reg 377] } } :=
  codeSlice_at shardCode_ok (i := 365) (by kernel_rfl)

theorem code_878 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[878]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 582, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 378, PTX.Opnd.reg 379] } } :=
  codeSlice_at shardCode_ok (i := 366) (by kernel_rfl)

theorem code_879 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[879]? = some
    { guard := none,
      op := PTX.Op.tcLd [382, 381, 384, 383, 386, 385, 388, 387, 390, 389, 392, 391, 394, 393, 396,
          395] 380 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 367) (by kernel_rfl)

theorem code_880 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[880]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 368) (by kernel_rfl)

theorem code_881 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[881]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 584, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 381, PTX.Opnd.reg 382] } } :=
  codeSlice_at shardCode_ok (i := 369) (by kernel_rfl)

theorem code_882 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[882]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 585, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 383, PTX.Opnd.reg 384] } } :=
  codeSlice_at shardCode_ok (i := 370) (by kernel_rfl)

theorem code_883 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[883]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 586, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 385, PTX.Opnd.reg 386] } } :=
  codeSlice_at shardCode_ok (i := 371) (by kernel_rfl)

theorem code_884 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[884]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 587, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 387, PTX.Opnd.reg 388] } } :=
  codeSlice_at shardCode_ok (i := 372) (by kernel_rfl)

theorem code_885 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[885]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 589, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 389, PTX.Opnd.reg 390] } } :=
  codeSlice_at shardCode_ok (i := 373) (by kernel_rfl)

theorem code_886 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[886]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 590, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 391, PTX.Opnd.reg 392] } } :=
  codeSlice_at shardCode_ok (i := 374) (by kernel_rfl)

theorem code_887 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[887]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 591, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 393, PTX.Opnd.reg 394] } } :=
  codeSlice_at shardCode_ok (i := 375) (by kernel_rfl)

theorem code_888 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[888]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 592, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 395, PTX.Opnd.reg 396] } } :=
  codeSlice_at shardCode_ok (i := 376) (by kernel_rfl)

theorem code_889 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[889]? = some
    { guard := none,
      op := PTX.Op.tcLd [399, 398, 401, 400, 403, 402, 405, 404, 407, 406, 409, 408, 411, 410, 413,
          412] 397 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 377) (by kernel_rfl)

theorem code_890 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[890]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 378) (by kernel_rfl)

theorem code_891 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[891]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 602, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 398, PTX.Opnd.reg 399] } } :=
  codeSlice_at shardCode_ok (i := 379) (by kernel_rfl)

theorem code_892 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[892]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 603, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 400, PTX.Opnd.reg 401] } } :=
  codeSlice_at shardCode_ok (i := 380) (by kernel_rfl)

theorem code_893 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[893]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 604, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 402, PTX.Opnd.reg 403] } } :=
  codeSlice_at shardCode_ok (i := 381) (by kernel_rfl)

theorem code_894 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[894]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 605, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 404, PTX.Opnd.reg 405] } } :=
  codeSlice_at shardCode_ok (i := 382) (by kernel_rfl)

theorem code_895 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[895]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 607, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 406, PTX.Opnd.reg 407] } } :=
  codeSlice_at shardCode_ok (i := 383) (by kernel_rfl)

theorem code_896 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[896]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 608, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 408, PTX.Opnd.reg 409] } } :=
  codeSlice_at shardCode_ok (i := 384) (by kernel_rfl)

theorem code_897 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[897]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 609, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 410, PTX.Opnd.reg 411] } } :=
  codeSlice_at shardCode_ok (i := 385) (by kernel_rfl)

theorem code_898 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[898]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 610, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 412, PTX.Opnd.reg 413] } } :=
  codeSlice_at shardCode_ok (i := 386) (by kernel_rfl)

theorem code_899 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[899]? = some
    { guard := none,
      op := PTX.Op.tcLd [416, 415, 418, 417, 420, 419, 422, 421, 424, 423, 426, 425, 428, 427, 430,
          429] 414 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 387) (by kernel_rfl)

theorem code_900 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[900]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 388) (by kernel_rfl)

theorem code_901 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[901]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 612, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 415, PTX.Opnd.reg 416] } } :=
  codeSlice_at shardCode_ok (i := 389) (by kernel_rfl)

theorem code_902 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[902]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 613, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 417, PTX.Opnd.reg 418] } } :=
  codeSlice_at shardCode_ok (i := 390) (by kernel_rfl)

theorem code_903 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[903]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 614, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 419, PTX.Opnd.reg 420] } } :=
  codeSlice_at shardCode_ok (i := 391) (by kernel_rfl)

theorem code_904 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[904]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 615, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 421, PTX.Opnd.reg 422] } } :=
  codeSlice_at shardCode_ok (i := 392) (by kernel_rfl)

theorem code_905 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[905]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 617, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 423, PTX.Opnd.reg 424] } } :=
  codeSlice_at shardCode_ok (i := 393) (by kernel_rfl)

theorem code_906 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[906]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 618, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 425, PTX.Opnd.reg 426] } } :=
  codeSlice_at shardCode_ok (i := 394) (by kernel_rfl)

theorem code_907 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[907]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 619, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 427, PTX.Opnd.reg 428] } } :=
  codeSlice_at shardCode_ok (i := 395) (by kernel_rfl)

theorem code_908 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[908]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 620, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 429, PTX.Opnd.reg 430] } } :=
  codeSlice_at shardCode_ok (i := 396) (by kernel_rfl)

theorem code_909 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[909]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 432],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 397) (by kernel_rfl)

theorem code_910 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[910]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.mapa false 32 433 (PTX.Opnd.reg 431) (PTX.Opnd.reg 432)) } :=
  codeSlice_at shardCode_ok (i := 398) (by kernel_rfl)

theorem code_911 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[911]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 434],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 399) (by kernel_rfl)

theorem code_912 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[912]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 1031], srcs := [PTX.Opnd.reg 434, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 400) (by kernel_rfl)

theorem code_913 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[913]? = some
    { guard := some (1031, false),
      op := PTX.Op.mbarArrive 433 0 (PTX.Opnd.imm 0) (PTX.Opnd.imm 1) true true (PTX.MbarScope.cta)
        none } :=
  codeSlice_at shardCode_ok (i := 401) (by kernel_rfl)

theorem code_914 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[914]? = some
    { guard := none, op := PTX.Op.bulkWait (PTX.BulkGroup.WaitMode.read) 1 } :=
  codeSlice_at shardCode_ok (i := 402) (by kernel_rfl)

theorem code_915 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[915]? = some
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.reg 435) (PTX.Opnd.imm 128) true } :=
  codeSlice_at shardCode_ok (i := 403) (by kernel_rfl)

theorem code_916 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[916]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 573 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 436, PTX.Opnd.reg 437, PTX.Opnd.reg 438, PTX.Opnd.reg 439],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 404) (by kernel_rfl)

theorem code_917 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[917]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 578 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 440, PTX.Opnd.reg 441, PTX.Opnd.reg 442, PTX.Opnd.reg 443],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 405) (by kernel_rfl)

theorem code_918 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[918]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 583 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 444, PTX.Opnd.reg 445, PTX.Opnd.reg 446, PTX.Opnd.reg 447],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 406) (by kernel_rfl)

theorem code_919 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[919]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 588 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 448, PTX.Opnd.reg 449, PTX.Opnd.reg 450, PTX.Opnd.reg 451],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 407) (by kernel_rfl)

theorem code_920 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[920]? = some
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.reg 435) (PTX.Opnd.imm 128) true } :=
  codeSlice_at shardCode_ok (i := 408) (by kernel_rfl)

theorem code_921 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[921]? = some
    { guard := some (11, false), op := PTX.Op.bra 932 false } :=
  codeSlice_at shardCode_ok (i := 409) (by kernel_rfl)

theorem code_922 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[922]? = some
    { guard := none,
      op := PTX.Op.fence (PTX.FenceInstr.proxy
          (PTX.ProxyFence.async (some (PTX.StateSpace.shared (PTX.SharedWindow.cta)))) none
          none) } :=
  codeSlice_at shardCode_ok (i := 410) (by kernel_rfl)

theorem code_923 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[923]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 453], srcs := [PTX.Opnd.reg 888, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 411) (by kernel_rfl)

theorem code_924 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[924]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 455], srcs := [PTX.Opnd.reg 887, PTX.Opnd.imm 9] } } :=
  codeSlice_at shardCode_ok (i := 412) (by kernel_rfl)

theorem code_925 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[925]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 452],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 413) (by kernel_rfl)

theorem code_926 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[926]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 456], srcs := [PTX.Opnd.reg 452, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 414) (by kernel_rfl)

theorem code_927 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[927]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 457], srcs := [PTX.Opnd.reg 455, PTX.Opnd.reg 54] } } :=
  codeSlice_at shardCode_ok (i := 415) (by kernel_rfl)

theorem code_928 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[928]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 454], srcs := [PTX.Opnd.reg 457, PTX.Opnd.reg 456] } } :=
  codeSlice_at shardCode_ok (i := 416) (by kernel_rfl)

theorem code_929 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[929]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 907 (PTX.Opnd.reg 894)) } :=
  codeSlice_at shardCode_ok (i := 417) (by kernel_rfl)

theorem code_930 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[930]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 908],
          srcs := [PTX.Opnd.imm 1364590687093260288] } } :=
  codeSlice_at shardCode_ok (i := 418) (by kernel_rfl)

theorem code_931 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[931]? = some
    { guard := none,
      op := PTX.Op.cpTensorStore (PTX.Opnd.reg 907) [PTX.Opnd.reg 453, PTX.Opnd.reg 454] 596 0
        (some (PTX.Opnd.reg 908)) (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 419) (by kernel_rfl)

theorem code_932 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[932]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 12], srcs := [PTX.Opnd.reg 53, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 420) (by kernel_rfl)

theorem code_933 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[933]? = some
    { guard := none, op := PTX.Op.bulkCommit } :=
  codeSlice_at shardCode_ok (i := 421) (by kernel_rfl)

theorem code_934 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[934]? = some
    { guard := none, op := PTX.Op.bulkWait (PTX.BulkGroup.WaitMode.read) 1 } :=
  codeSlice_at shardCode_ok (i := 422) (by kernel_rfl)

theorem code_935 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[935]? = some
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.reg 435) (PTX.Opnd.imm 128) true } :=
  codeSlice_at shardCode_ok (i := 423) (by kernel_rfl)

theorem code_936 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[936]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 601 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 458, PTX.Opnd.reg 459, PTX.Opnd.reg 460, PTX.Opnd.reg 461],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 424) (by kernel_rfl)

theorem code_937 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[937]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 606 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 462, PTX.Opnd.reg 463, PTX.Opnd.reg 464, PTX.Opnd.reg 465],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 425) (by kernel_rfl)

theorem code_938 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[938]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 611 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 466, PTX.Opnd.reg 467, PTX.Opnd.reg 468, PTX.Opnd.reg 469],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 426) (by kernel_rfl)

theorem code_939 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[939]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 616 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 470, PTX.Opnd.reg 471, PTX.Opnd.reg 472, PTX.Opnd.reg 473],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 427) (by kernel_rfl)

theorem code_940 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[940]? = some
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.reg 435) (PTX.Opnd.imm 128) true } :=
  codeSlice_at shardCode_ok (i := 428) (by kernel_rfl)

theorem code_941 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[941]? = some
    { guard := some (12, false), op := PTX.Op.bra 953 false } :=
  codeSlice_at shardCode_ok (i := 429) (by kernel_rfl)

theorem code_942 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[942]? = some
    { guard := none,
      op := PTX.Op.fence (PTX.FenceInstr.proxy
          (PTX.ProxyFence.async (some (PTX.StateSpace.shared (PTX.SharedWindow.cta)))) none
          none) } :=
  codeSlice_at shardCode_ok (i := 430) (by kernel_rfl)

theorem code_943 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[943]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 477], srcs := [PTX.Opnd.reg 888, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 431) (by kernel_rfl)

theorem code_944 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[944]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 475], srcs := [PTX.Opnd.reg 477, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 432) (by kernel_rfl)

theorem code_945 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[945]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 478], srcs := [PTX.Opnd.reg 887, PTX.Opnd.imm 9] } } :=
  codeSlice_at shardCode_ok (i := 433) (by kernel_rfl)

theorem code_946 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[946]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 474],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 434) (by kernel_rfl)

theorem code_947 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[947]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 479], srcs := [PTX.Opnd.reg 474, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 435) (by kernel_rfl)

theorem code_948 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[948]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 480], srcs := [PTX.Opnd.reg 478, PTX.Opnd.reg 54] } } :=
  codeSlice_at shardCode_ok (i := 436) (by kernel_rfl)

theorem code_949 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[949]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 476], srcs := [PTX.Opnd.reg 480, PTX.Opnd.reg 479] } } :=
  codeSlice_at shardCode_ok (i := 437) (by kernel_rfl)

theorem code_950 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[950]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 909 (PTX.Opnd.reg 894)) } :=
  codeSlice_at shardCode_ok (i := 438) (by kernel_rfl)

theorem code_951 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[951]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 910],
          srcs := [PTX.Opnd.imm 1364590687093260288] } } :=
  codeSlice_at shardCode_ok (i := 439) (by kernel_rfl)

theorem code_952 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[952]? = some
    { guard := none,
      op := PTX.Op.cpTensorStore (PTX.Opnd.reg 909) [PTX.Opnd.reg 475, PTX.Opnd.reg 476] 624 0
        (some (PTX.Opnd.reg 910)) (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 440) (by kernel_rfl)

theorem code_953 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[953]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 13], srcs := [PTX.Opnd.reg 53, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 441) (by kernel_rfl)

theorem code_954 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[954]? = some
    { guard := none, op := PTX.Op.bulkCommit } :=
  codeSlice_at shardCode_ok (i := 442) (by kernel_rfl)

theorem code_955 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[955]? = some
    { guard := none, op := PTX.Op.bulkWait (PTX.BulkGroup.WaitMode.read) 1 } :=
  codeSlice_at shardCode_ok (i := 443) (by kernel_rfl)

theorem code_956 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[956]? = some
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.reg 435) (PTX.Opnd.imm 128) true } :=
  codeSlice_at shardCode_ok (i := 444) (by kernel_rfl)

theorem code_957 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[957]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 573 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 481, PTX.Opnd.reg 482, PTX.Opnd.reg 483, PTX.Opnd.reg 484],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 445) (by kernel_rfl)

theorem code_958 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[958]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 578 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 485, PTX.Opnd.reg 486, PTX.Opnd.reg 487, PTX.Opnd.reg 488],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 446) (by kernel_rfl)

theorem code_959 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[959]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 583 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 489, PTX.Opnd.reg 490, PTX.Opnd.reg 491, PTX.Opnd.reg 492],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 447) (by kernel_rfl)

theorem code_960 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[960]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 588 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 493, PTX.Opnd.reg 494, PTX.Opnd.reg 495, PTX.Opnd.reg 496],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 448) (by kernel_rfl)

theorem code_961 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[961]? = some
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.reg 435) (PTX.Opnd.imm 128) true } :=
  codeSlice_at shardCode_ok (i := 449) (by kernel_rfl)

theorem code_962 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[962]? = some
    { guard := some (13, false), op := PTX.Op.bra 974 false } :=
  codeSlice_at shardCode_ok (i := 450) (by kernel_rfl)

theorem code_963 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[963]? = some
    { guard := none,
      op := PTX.Op.fence (PTX.FenceInstr.proxy
          (PTX.ProxyFence.async (some (PTX.StateSpace.shared (PTX.SharedWindow.cta)))) none
          none) } :=
  codeSlice_at shardCode_ok (i := 451) (by kernel_rfl)

theorem code_964 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[964]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 500], srcs := [PTX.Opnd.reg 888, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 452) (by kernel_rfl)

theorem code_965 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[965]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 498], srcs := [PTX.Opnd.reg 500, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 453) (by kernel_rfl)

theorem code_966 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[966]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 501], srcs := [PTX.Opnd.reg 887, PTX.Opnd.imm 9] } } :=
  codeSlice_at shardCode_ok (i := 454) (by kernel_rfl)

theorem code_967 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[967]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 497],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 455) (by kernel_rfl)

theorem code_968 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[968]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 502], srcs := [PTX.Opnd.reg 497, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 456) (by kernel_rfl)

theorem code_969 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[969]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 503], srcs := [PTX.Opnd.reg 501, PTX.Opnd.reg 54] } } :=
  codeSlice_at shardCode_ok (i := 457) (by kernel_rfl)

theorem code_970 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[970]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 499], srcs := [PTX.Opnd.reg 503, PTX.Opnd.reg 502] } } :=
  codeSlice_at shardCode_ok (i := 458) (by kernel_rfl)

theorem code_971 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[971]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 911 (PTX.Opnd.reg 894)) } :=
  codeSlice_at shardCode_ok (i := 459) (by kernel_rfl)

theorem code_972 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[972]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 912],
          srcs := [PTX.Opnd.imm 1364590687093260288] } } :=
  codeSlice_at shardCode_ok (i := 460) (by kernel_rfl)

theorem code_973 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[973]? = some
    { guard := none,
      op := PTX.Op.cpTensorStore (PTX.Opnd.reg 911) [PTX.Opnd.reg 498, PTX.Opnd.reg 499] 596 0
        (some (PTX.Opnd.reg 912)) (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 461) (by kernel_rfl)

theorem code_974 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[974]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 14], srcs := [PTX.Opnd.reg 53, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 462) (by kernel_rfl)

theorem code_975 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[975]? = some
    { guard := none, op := PTX.Op.bulkCommit } :=
  codeSlice_at shardCode_ok (i := 463) (by kernel_rfl)

theorem code_976 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[976]? = some
    { guard := none, op := PTX.Op.bulkWait (PTX.BulkGroup.WaitMode.read) 1 } :=
  codeSlice_at shardCode_ok (i := 464) (by kernel_rfl)

theorem code_977 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[977]? = some
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.reg 435) (PTX.Opnd.imm 128) true } :=
  codeSlice_at shardCode_ok (i := 465) (by kernel_rfl)

theorem code_978 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[978]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 601 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 504, PTX.Opnd.reg 505, PTX.Opnd.reg 506, PTX.Opnd.reg 507],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 466) (by kernel_rfl)

theorem code_979 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[979]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 606 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 508, PTX.Opnd.reg 509, PTX.Opnd.reg 510, PTX.Opnd.reg 511],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 467) (by kernel_rfl)

theorem code_980 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[980]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 611 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 512, PTX.Opnd.reg 513, PTX.Opnd.reg 514, PTX.Opnd.reg 515],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 468) (by kernel_rfl)

theorem code_981 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[981]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 616 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 516, PTX.Opnd.reg 517, PTX.Opnd.reg 518, PTX.Opnd.reg 519],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 469) (by kernel_rfl)

theorem code_982 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[982]? = some
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.reg 435) (PTX.Opnd.imm 128) true } :=
  codeSlice_at shardCode_ok (i := 470) (by kernel_rfl)

theorem code_983 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[983]? = some
    { guard := some (14, false), op := PTX.Op.bra 995 false } :=
  codeSlice_at shardCode_ok (i := 471) (by kernel_rfl)

theorem code_984 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[984]? = some
    { guard := none,
      op := PTX.Op.fence (PTX.FenceInstr.proxy
          (PTX.ProxyFence.async (some (PTX.StateSpace.shared (PTX.SharedWindow.cta)))) none
          none) } :=
  codeSlice_at shardCode_ok (i := 472) (by kernel_rfl)

theorem code_985 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[985]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 523], srcs := [PTX.Opnd.reg 888, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 473) (by kernel_rfl)

theorem code_986 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[986]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 521], srcs := [PTX.Opnd.reg 523, PTX.Opnd.imm 96] } } :=
  codeSlice_at shardCode_ok (i := 474) (by kernel_rfl)

theorem code_987 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[987]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 524], srcs := [PTX.Opnd.reg 887, PTX.Opnd.imm 9] } } :=
  codeSlice_at shardCode_ok (i := 475) (by kernel_rfl)

theorem code_988 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[988]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 520],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 476) (by kernel_rfl)

theorem code_989 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[989]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 525], srcs := [PTX.Opnd.reg 520, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 477) (by kernel_rfl)

theorem code_990 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[990]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 526], srcs := [PTX.Opnd.reg 524, PTX.Opnd.reg 54] } } :=
  codeSlice_at shardCode_ok (i := 478) (by kernel_rfl)

theorem code_991 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[991]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 522], srcs := [PTX.Opnd.reg 526, PTX.Opnd.reg 525] } } :=
  codeSlice_at shardCode_ok (i := 479) (by kernel_rfl)

theorem code_992 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[992]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 913 (PTX.Opnd.reg 894)) } :=
  codeSlice_at shardCode_ok (i := 480) (by kernel_rfl)

theorem code_993 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[993]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 914],
          srcs := [PTX.Opnd.imm 1364590687093260288] } } :=
  codeSlice_at shardCode_ok (i := 481) (by kernel_rfl)

theorem code_994 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[994]? = some
    { guard := none,
      op := PTX.Op.cpTensorStore (PTX.Opnd.reg 913) [PTX.Opnd.reg 521, PTX.Opnd.reg 522] 624 0
        (some (PTX.Opnd.reg 914)) (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 482) (by kernel_rfl)

theorem code_995 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[995]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 15], srcs := [PTX.Opnd.reg 53, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 483) (by kernel_rfl)

theorem code_996 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[996]? = some
    { guard := none, op := PTX.Op.bulkCommit } :=
  codeSlice_at shardCode_ok (i := 484) (by kernel_rfl)

theorem code_997 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[997]? = some
    { guard := none, op := PTX.Op.bulkWait (PTX.BulkGroup.WaitMode.read) 1 } :=
  codeSlice_at shardCode_ok (i := 485) (by kernel_rfl)

theorem code_998 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[998]? = some
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.reg 435) (PTX.Opnd.imm 128) true } :=
  codeSlice_at shardCode_ok (i := 486) (by kernel_rfl)

theorem code_999 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[999]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 573 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 527, PTX.Opnd.reg 528, PTX.Opnd.reg 529, PTX.Opnd.reg 530],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 487) (by kernel_rfl)

theorem code_1000 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1000]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 578 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 531, PTX.Opnd.reg 532, PTX.Opnd.reg 533, PTX.Opnd.reg 534],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 488) (by kernel_rfl)

theorem code_1001 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1001]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 583 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 535, PTX.Opnd.reg 536, PTX.Opnd.reg 537, PTX.Opnd.reg 538],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 489) (by kernel_rfl)

theorem code_1002 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1002]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 588 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 539, PTX.Opnd.reg 540, PTX.Opnd.reg 541, PTX.Opnd.reg 542],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 490) (by kernel_rfl)

theorem code_1003 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1003]? = some
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.reg 435) (PTX.Opnd.imm 128) true } :=
  codeSlice_at shardCode_ok (i := 491) (by kernel_rfl)

theorem code_1004 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1004]? = some
    { guard := some (15, false), op := PTX.Op.bra 1016 false } :=
  codeSlice_at shardCode_ok (i := 492) (by kernel_rfl)

theorem code_1005 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1005]? = some
    { guard := none,
      op := PTX.Op.fence (PTX.FenceInstr.proxy
          (PTX.ProxyFence.async (some (PTX.StateSpace.shared (PTX.SharedWindow.cta)))) none
          none) } :=
  codeSlice_at shardCode_ok (i := 493) (by kernel_rfl)

theorem code_1006 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1006]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 546], srcs := [PTX.Opnd.reg 888, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 494) (by kernel_rfl)

theorem code_1007 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1007]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 544], srcs := [PTX.Opnd.reg 546, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 495) (by kernel_rfl)

theorem code_1008 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1008]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 547], srcs := [PTX.Opnd.reg 887, PTX.Opnd.imm 9] } } :=
  codeSlice_at shardCode_ok (i := 496) (by kernel_rfl)

theorem code_1009 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1009]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 543],
          srcs := [PTX.Opnd.sreg
              { name := PTX.SRegName.clusterCtaid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 497) (by kernel_rfl)

theorem code_1010 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1010]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 548], srcs := [PTX.Opnd.reg 543, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 498) (by kernel_rfl)

theorem code_1011 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1011]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 549], srcs := [PTX.Opnd.reg 547, PTX.Opnd.reg 54] } } :=
  codeSlice_at shardCode_ok (i := 499) (by kernel_rfl)

theorem code_1012 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1012]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 545], srcs := [PTX.Opnd.reg 549, PTX.Opnd.reg 548] } } :=
  codeSlice_at shardCode_ok (i := 500) (by kernel_rfl)

theorem code_1013 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1013]? = some
    { guard := none,
      op := PTX.Op.addr
        (PTX.AddrInstr.cvta false (PTX.StateSpace.param) 64 915 (PTX.Opnd.reg 894)) } :=
  codeSlice_at shardCode_ok (i := 501) (by kernel_rfl)

theorem code_1014 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1014]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 916],
          srcs := [PTX.Opnd.imm 1364590687093260288] } } :=
  codeSlice_at shardCode_ok (i := 502) (by kernel_rfl)

theorem code_1015 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1015]? = some
    { guard := none,
      op := PTX.Op.cpTensorStore (PTX.Opnd.reg 915) [PTX.Opnd.reg 544, PTX.Opnd.reg 545] 596 0
        (some (PTX.Opnd.reg 916)) (PTX.TensorMode.tile) none } :=
  codeSlice_at shardCode_ok (i := 503) (by kernel_rfl)

theorem code_1016 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1016]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 16], srcs := [PTX.Opnd.reg 53, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 504) (by kernel_rfl)

theorem code_1017 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1017]? = some
    { guard := none, op := PTX.Op.bulkCommit } :=
  codeSlice_at shardCode_ok (i := 505) (by kernel_rfl)

theorem code_1018 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1018]? = some
    { guard := none, op := PTX.Op.bulkWait (PTX.BulkGroup.WaitMode.read) 1 } :=
  codeSlice_at shardCode_ok (i := 506) (by kernel_rfl)

theorem code_1019 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1019]? = some
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.reg 435) (PTX.Opnd.imm 128) true } :=
  codeSlice_at shardCode_ok (i := 507) (by kernel_rfl)

theorem code_1020 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1020]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 601 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 550, PTX.Opnd.reg 551, PTX.Opnd.reg 552, PTX.Opnd.reg 553],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 508) (by kernel_rfl)

theorem code_1021 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1021]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 606 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 554, PTX.Opnd.reg 555, PTX.Opnd.reg 556, PTX.Opnd.reg 557],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 509) (by kernel_rfl)

theorem code_1022 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1022]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 611 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 558, PTX.Opnd.reg 559, PTX.Opnd.reg 560, PTX.Opnd.reg 561],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 510) (by kernel_rfl)

theorem code_1023 : PTX.Kernels.Fp16Gemm8192.Decoded.kernel.code[1023]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.u) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 616 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 562, PTX.Opnd.reg 563, PTX.Opnd.reg 564, PTX.Opnd.reg 565],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 511) (by kernel_rfl)

end PTX.Kernels.Fp16Gemm8192.Flow

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Cert.Shard13

@[expose] public section

set_option linter.style.longLine false

namespace PTX.Kernels.TmlFa4Fwd.Flow
open PTX PTX.V5.Cert PTX.Kernels.TmlFa4Fwd.Proof.Shard13

theorem code_6656 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6656]? = some
    { guard := some (643, false), op := PTX.Op.bra 7605 false } :=
  codeSlice_at shardCode_ok (i := 0) rfl

theorem code_6657 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6657]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.neg, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7254], srcs := [PTX.Opnd.reg 1491] } } :=
  codeSlice_at shardCode_ok (i := 1) rfl

theorem code_6658 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6658]? = some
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
                16gmemalign16o1i64div8_0_param_12" false, off := 0 }, dsts := [some 7133],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 2) rfl

theorem code_6659 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6659]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8692],
          srcs := [PTX.Opnd.reg 7133, PTX.Opnd.reg 7133] } } :=
  codeSlice_at shardCode_ok (i := 3) rfl

theorem code_6660 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6660]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7255],
          srcs := [PTX.Opnd.reg 7256] } } :=
  codeSlice_at shardCode_ok (i := 4) rfl

theorem code_6661 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6661]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 644], srcs := [PTX.Opnd.reg 1062, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 5) rfl

theorem code_6662 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6662]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5176],
          srcs := [PTX.Opnd.imm 128, PTX.Opnd.imm 0, PTX.Opnd.reg 644] } } :=
  codeSlice_at shardCode_ok (i := 6) rfl

theorem code_6663 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6663]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 5177],
          srcs := [PTX.Opnd.sreg { name := PTX.SRegName.tid, dim := some (PTX.Dim.x) }] } } :=
  codeSlice_at shardCode_ok (i := 7) rfl

theorem code_6664 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6664]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5178], srcs := [PTX.Opnd.reg 5177, PTX.Opnd.imm 16] } } :=
  codeSlice_at shardCode_ok (i := 8) rfl

theorem code_6665 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6665]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5179], srcs := [PTX.Opnd.reg 5178, PTX.Opnd.imm 6291456] } } :=
  codeSlice_at shardCode_ok (i := 9) rfl

theorem code_6666 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6666]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5180], srcs := [PTX.Opnd.reg 5176, PTX.Opnd.reg 5179] } } :=
  codeSlice_at shardCode_ok (i := 10) rfl

theorem code_6667 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6667]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5181], srcs := [PTX.Opnd.reg 5180, PTX.Opnd.imm 96] } } :=
  codeSlice_at shardCode_ok (i := 11) rfl

theorem code_6668 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6668]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5182], srcs := [PTX.Opnd.reg 5180, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 12) rfl

theorem code_6669 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6669]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5183], srcs := [PTX.Opnd.reg 5180, PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 13) rfl

theorem code_6670 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6670]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5184], srcs := [PTX.Opnd.reg 5180, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 14) rfl

theorem code_6671 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6671]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5185], srcs := [PTX.Opnd.reg 5180, PTX.Opnd.imm 80] } } :=
  codeSlice_at shardCode_ok (i := 15) rfl

theorem code_6672 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6672]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 16, sat := false,
          dsts := [some 1055],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 644] } } :=
  codeSlice_at shardCode_ok (i := 16) rfl

theorem code_6673 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6673]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 16,
          sat := false, dsts := [some 5186], srcs := [PTX.Opnd.reg 1055, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 17) rfl

theorem code_6674 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6674]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5187], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 5186] } } :=
  codeSlice_at shardCode_ok (i := 18) rfl

theorem code_6675 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6675]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5126], srcs := [PTX.Opnd.reg 5187, PTX.Opnd.imm 80] } } :=
  codeSlice_at shardCode_ok (i := 19) rfl

theorem code_6676 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6676]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9821 5126 0 (PTX.Opnd.reg 7253) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 20) rfl

theorem code_6677 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6677]? = some
    { guard := some (9821, false), op := PTX.Op.bra 6679 true } :=
  codeSlice_at shardCode_ok (i := 21) rfl

theorem code_6678 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6678]? = some
    { guard := none, op := PTX.Op.bra 6676 true } :=
  codeSlice_at shardCode_ok (i := 22) rfl

theorem code_6679 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6679]? = some
    { guard := none,
      op := PTX.Op.tcLd [5188, 5189, 5190, 5191, 5192, 5193, 5194, 5195, 5196, 5197, 5198, 5199,
          5200, 5201, 5202, 5203, 5204, 5205, 5206, 5207, 5208, 5209, 5210, 5211, 5212, 5213, 5214,
          5215, 5216, 5217, 5218, 5219] 5180 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 23) rfl

theorem code_6680 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6680]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7442],
          srcs := [PTX.Opnd.reg 5218, PTX.Opnd.reg 5219] } } :=
  codeSlice_at shardCode_ok (i := 24) rfl

theorem code_6681 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6681]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7441],
          srcs := [PTX.Opnd.reg 5216, PTX.Opnd.reg 5217] } } :=
  codeSlice_at shardCode_ok (i := 25) rfl

theorem code_6682 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6682]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7440],
          srcs := [PTX.Opnd.reg 5214, PTX.Opnd.reg 5215] } } :=
  codeSlice_at shardCode_ok (i := 26) rfl

theorem code_6683 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6683]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7439],
          srcs := [PTX.Opnd.reg 5212, PTX.Opnd.reg 5213] } } :=
  codeSlice_at shardCode_ok (i := 27) rfl

theorem code_6684 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6684]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7438],
          srcs := [PTX.Opnd.reg 5210, PTX.Opnd.reg 5211] } } :=
  codeSlice_at shardCode_ok (i := 28) rfl

theorem code_6685 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6685]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7437],
          srcs := [PTX.Opnd.reg 5208, PTX.Opnd.reg 5209] } } :=
  codeSlice_at shardCode_ok (i := 29) rfl

theorem code_6686 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6686]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7436],
          srcs := [PTX.Opnd.reg 5206, PTX.Opnd.reg 5207] } } :=
  codeSlice_at shardCode_ok (i := 30) rfl

theorem code_6687 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6687]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7435],
          srcs := [PTX.Opnd.reg 5204, PTX.Opnd.reg 5205] } } :=
  codeSlice_at shardCode_ok (i := 31) rfl

theorem code_6688 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6688]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7434],
          srcs := [PTX.Opnd.reg 5202, PTX.Opnd.reg 5203] } } :=
  codeSlice_at shardCode_ok (i := 32) rfl

theorem code_6689 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6689]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7433],
          srcs := [PTX.Opnd.reg 5200, PTX.Opnd.reg 5201] } } :=
  codeSlice_at shardCode_ok (i := 33) rfl

theorem code_6690 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6690]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7432],
          srcs := [PTX.Opnd.reg 5198, PTX.Opnd.reg 5199] } } :=
  codeSlice_at shardCode_ok (i := 34) rfl

theorem code_6691 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6691]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7431],
          srcs := [PTX.Opnd.reg 5196, PTX.Opnd.reg 5197] } } :=
  codeSlice_at shardCode_ok (i := 35) rfl

theorem code_6692 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6692]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8687],
          srcs := [PTX.Opnd.reg 5194, PTX.Opnd.reg 5195] } } :=
  codeSlice_at shardCode_ok (i := 36) rfl

theorem code_6693 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6693]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8688],
          srcs := [PTX.Opnd.reg 5192, PTX.Opnd.reg 5193] } } :=
  codeSlice_at shardCode_ok (i := 37) rfl

theorem code_6694 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6694]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8689],
          srcs := [PTX.Opnd.reg 5190, PTX.Opnd.reg 5191] } } :=
  codeSlice_at shardCode_ok (i := 38) rfl

theorem code_6695 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6695]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8690],
          srcs := [PTX.Opnd.reg 5188, PTX.Opnd.reg 5189] } } :=
  codeSlice_at shardCode_ok (i := 39) rfl

theorem code_6696 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6696]? = some
    { guard := none,
      op := PTX.Op.tcLd [5220, 5221, 5222, 5223, 5224, 5225, 5226, 5227, 5228, 5229, 5230, 5231,
          5232, 5233, 5234, 5235, 5236, 5237, 5238, 5239, 5240, 5241, 5242, 5243, 5244, 5245, 5246,
          5247, 5248, 5249, 5250, 5251] 5182 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 40) rfl

theorem code_6697 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6697]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7458],
          srcs := [PTX.Opnd.reg 5250, PTX.Opnd.reg 5251] } } :=
  codeSlice_at shardCode_ok (i := 41) rfl

theorem code_6698 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6698]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7457],
          srcs := [PTX.Opnd.reg 5248, PTX.Opnd.reg 5249] } } :=
  codeSlice_at shardCode_ok (i := 42) rfl

theorem code_6699 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6699]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7456],
          srcs := [PTX.Opnd.reg 5246, PTX.Opnd.reg 5247] } } :=
  codeSlice_at shardCode_ok (i := 43) rfl

theorem code_6700 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6700]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7455],
          srcs := [PTX.Opnd.reg 5244, PTX.Opnd.reg 5245] } } :=
  codeSlice_at shardCode_ok (i := 44) rfl

theorem code_6701 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6701]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7454],
          srcs := [PTX.Opnd.reg 5242, PTX.Opnd.reg 5243] } } :=
  codeSlice_at shardCode_ok (i := 45) rfl

theorem code_6702 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6702]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7453],
          srcs := [PTX.Opnd.reg 5240, PTX.Opnd.reg 5241] } } :=
  codeSlice_at shardCode_ok (i := 46) rfl

theorem code_6703 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6703]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7452],
          srcs := [PTX.Opnd.reg 5238, PTX.Opnd.reg 5239] } } :=
  codeSlice_at shardCode_ok (i := 47) rfl

theorem code_6704 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6704]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7451],
          srcs := [PTX.Opnd.reg 5236, PTX.Opnd.reg 5237] } } :=
  codeSlice_at shardCode_ok (i := 48) rfl

theorem code_6705 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6705]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7450],
          srcs := [PTX.Opnd.reg 5234, PTX.Opnd.reg 5235] } } :=
  codeSlice_at shardCode_ok (i := 49) rfl

theorem code_6706 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6706]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7449],
          srcs := [PTX.Opnd.reg 5232, PTX.Opnd.reg 5233] } } :=
  codeSlice_at shardCode_ok (i := 50) rfl

theorem code_6707 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6707]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7448],
          srcs := [PTX.Opnd.reg 5230, PTX.Opnd.reg 5231] } } :=
  codeSlice_at shardCode_ok (i := 51) rfl

theorem code_6708 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6708]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7447],
          srcs := [PTX.Opnd.reg 5228, PTX.Opnd.reg 5229] } } :=
  codeSlice_at shardCode_ok (i := 52) rfl

theorem code_6709 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6709]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7446],
          srcs := [PTX.Opnd.reg 5226, PTX.Opnd.reg 5227] } } :=
  codeSlice_at shardCode_ok (i := 53) rfl

theorem code_6710 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6710]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7445],
          srcs := [PTX.Opnd.reg 5224, PTX.Opnd.reg 5225] } } :=
  codeSlice_at shardCode_ok (i := 54) rfl

theorem code_6711 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6711]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7444],
          srcs := [PTX.Opnd.reg 5222, PTX.Opnd.reg 5223] } } :=
  codeSlice_at shardCode_ok (i := 55) rfl

theorem code_6712 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6712]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7443],
          srcs := [PTX.Opnd.reg 5220, PTX.Opnd.reg 5221] } } :=
  codeSlice_at shardCode_ok (i := 56) rfl

theorem code_6713 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6713]? = some
    { guard := none,
      op := PTX.Op.tcLd [5252, 5253, 5254, 5255, 5256, 5257, 5258, 5259, 5260, 5261, 5262, 5263,
          5264, 5265, 5266, 5267, 5268, 5269, 5270, 5271, 5272, 5273, 5274, 5275, 5276, 5277, 5278,
          5279, 5280, 5281, 5282, 5283] 5183 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 57) rfl

theorem code_6714 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6714]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7474],
          srcs := [PTX.Opnd.reg 5282, PTX.Opnd.reg 5283] } } :=
  codeSlice_at shardCode_ok (i := 58) rfl

theorem code_6715 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6715]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7473],
          srcs := [PTX.Opnd.reg 5280, PTX.Opnd.reg 5281] } } :=
  codeSlice_at shardCode_ok (i := 59) rfl

theorem code_6716 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6716]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7472],
          srcs := [PTX.Opnd.reg 5278, PTX.Opnd.reg 5279] } } :=
  codeSlice_at shardCode_ok (i := 60) rfl

theorem code_6717 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6717]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7471],
          srcs := [PTX.Opnd.reg 5276, PTX.Opnd.reg 5277] } } :=
  codeSlice_at shardCode_ok (i := 61) rfl

theorem code_6718 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6718]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7470],
          srcs := [PTX.Opnd.reg 5274, PTX.Opnd.reg 5275] } } :=
  codeSlice_at shardCode_ok (i := 62) rfl

theorem code_6719 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6719]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7469],
          srcs := [PTX.Opnd.reg 5272, PTX.Opnd.reg 5273] } } :=
  codeSlice_at shardCode_ok (i := 63) rfl

theorem code_6720 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6720]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7468],
          srcs := [PTX.Opnd.reg 5270, PTX.Opnd.reg 5271] } } :=
  codeSlice_at shardCode_ok (i := 64) rfl

theorem code_6721 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6721]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7467],
          srcs := [PTX.Opnd.reg 5268, PTX.Opnd.reg 5269] } } :=
  codeSlice_at shardCode_ok (i := 65) rfl

theorem code_6722 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6722]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7466],
          srcs := [PTX.Opnd.reg 5266, PTX.Opnd.reg 5267] } } :=
  codeSlice_at shardCode_ok (i := 66) rfl

theorem code_6723 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6723]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7465],
          srcs := [PTX.Opnd.reg 5264, PTX.Opnd.reg 5265] } } :=
  codeSlice_at shardCode_ok (i := 67) rfl

theorem code_6724 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6724]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7464],
          srcs := [PTX.Opnd.reg 5262, PTX.Opnd.reg 5263] } } :=
  codeSlice_at shardCode_ok (i := 68) rfl

theorem code_6725 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6725]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7463],
          srcs := [PTX.Opnd.reg 5260, PTX.Opnd.reg 5261] } } :=
  codeSlice_at shardCode_ok (i := 69) rfl

theorem code_6726 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6726]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7462],
          srcs := [PTX.Opnd.reg 5258, PTX.Opnd.reg 5259] } } :=
  codeSlice_at shardCode_ok (i := 70) rfl

theorem code_6727 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6727]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7461],
          srcs := [PTX.Opnd.reg 5256, PTX.Opnd.reg 5257] } } :=
  codeSlice_at shardCode_ok (i := 71) rfl

theorem code_6728 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6728]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7460],
          srcs := [PTX.Opnd.reg 5254, PTX.Opnd.reg 5255] } } :=
  codeSlice_at shardCode_ok (i := 72) rfl

theorem code_6729 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6729]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7459],
          srcs := [PTX.Opnd.reg 5252, PTX.Opnd.reg 5253] } } :=
  codeSlice_at shardCode_ok (i := 73) rfl

theorem code_6730 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6730]? = some
    { guard := none,
      op := PTX.Op.tcLd [5284, 5285, 5286, 5287, 5288, 5289, 5290, 5291, 5292, 5293, 5294, 5295,
          5296, 5297, 5298, 5299, 5300, 5301, 5302, 5303, 5304, 5305, 5306, 5307, 5308, 5309, 5310,
          5311, 5312, 5313, 5314, 5315] 5181 (PTX.TcShape.s32x32b) none } :=
  codeSlice_at shardCode_ok (i := 74) rfl

theorem code_6731 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6731]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7490],
          srcs := [PTX.Opnd.reg 5314, PTX.Opnd.reg 5315] } } :=
  codeSlice_at shardCode_ok (i := 75) rfl

theorem code_6732 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6732]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7489],
          srcs := [PTX.Opnd.reg 5312, PTX.Opnd.reg 5313] } } :=
  codeSlice_at shardCode_ok (i := 76) rfl

theorem code_6733 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6733]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7488],
          srcs := [PTX.Opnd.reg 5310, PTX.Opnd.reg 5311] } } :=
  codeSlice_at shardCode_ok (i := 77) rfl

theorem code_6734 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6734]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7487],
          srcs := [PTX.Opnd.reg 5308, PTX.Opnd.reg 5309] } } :=
  codeSlice_at shardCode_ok (i := 78) rfl

theorem code_6735 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6735]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7486],
          srcs := [PTX.Opnd.reg 5306, PTX.Opnd.reg 5307] } } :=
  codeSlice_at shardCode_ok (i := 79) rfl

theorem code_6736 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6736]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7485],
          srcs := [PTX.Opnd.reg 5304, PTX.Opnd.reg 5305] } } :=
  codeSlice_at shardCode_ok (i := 80) rfl

theorem code_6737 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6737]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7484],
          srcs := [PTX.Opnd.reg 5302, PTX.Opnd.reg 5303] } } :=
  codeSlice_at shardCode_ok (i := 81) rfl

theorem code_6738 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6738]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7483],
          srcs := [PTX.Opnd.reg 5300, PTX.Opnd.reg 5301] } } :=
  codeSlice_at shardCode_ok (i := 82) rfl

theorem code_6739 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6739]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7482],
          srcs := [PTX.Opnd.reg 5298, PTX.Opnd.reg 5299] } } :=
  codeSlice_at shardCode_ok (i := 83) rfl

theorem code_6740 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6740]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7481],
          srcs := [PTX.Opnd.reg 5296, PTX.Opnd.reg 5297] } } :=
  codeSlice_at shardCode_ok (i := 84) rfl

theorem code_6741 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6741]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7480],
          srcs := [PTX.Opnd.reg 5294, PTX.Opnd.reg 5295] } } :=
  codeSlice_at shardCode_ok (i := 85) rfl

theorem code_6742 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6742]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7479],
          srcs := [PTX.Opnd.reg 5292, PTX.Opnd.reg 5293] } } :=
  codeSlice_at shardCode_ok (i := 86) rfl

theorem code_6743 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6743]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7478],
          srcs := [PTX.Opnd.reg 5290, PTX.Opnd.reg 5291] } } :=
  codeSlice_at shardCode_ok (i := 87) rfl

theorem code_6744 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6744]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7477],
          srcs := [PTX.Opnd.reg 5288, PTX.Opnd.reg 5289] } } :=
  codeSlice_at shardCode_ok (i := 88) rfl

theorem code_6745 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6745]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7476],
          srcs := [PTX.Opnd.reg 5286, PTX.Opnd.reg 5287] } } :=
  codeSlice_at shardCode_ok (i := 89) rfl

theorem code_6746 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6746]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 7475],
          srcs := [PTX.Opnd.reg 5284, PTX.Opnd.reg 5285] } } :=
  codeSlice_at shardCode_ok (i := 90) rfl

theorem code_6747 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6747]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5316, some 5317], srcs := [PTX.Opnd.reg 8690] } } :=
  codeSlice_at shardCode_ok (i := 91) rfl

theorem code_6748 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6748]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5318],
          srcs := [PTX.Opnd.reg 7255, PTX.Opnd.reg 5316, PTX.Opnd.reg 5317] } } :=
  codeSlice_at shardCode_ok (i := 92) rfl

theorem code_6749 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6749]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5319, some 5320], srcs := [PTX.Opnd.reg 8689] } } :=
  codeSlice_at shardCode_ok (i := 93) rfl

theorem code_6750 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6750]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5321], srcs := [PTX.Opnd.reg 5319, PTX.Opnd.reg 5320] } } :=
  codeSlice_at shardCode_ok (i := 94) rfl

theorem code_6751 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6751]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5322, some 5323], srcs := [PTX.Opnd.reg 8688] } } :=
  codeSlice_at shardCode_ok (i := 95) rfl

theorem code_6752 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6752]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5324], srcs := [PTX.Opnd.reg 5322, PTX.Opnd.reg 5323] } } :=
  codeSlice_at shardCode_ok (i := 96) rfl

theorem code_6753 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6753]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5325, some 5326], srcs := [PTX.Opnd.reg 8687] } } :=
  codeSlice_at shardCode_ok (i := 97) rfl

theorem code_6754 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6754]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5327], srcs := [PTX.Opnd.reg 5325, PTX.Opnd.reg 5326] } } :=
  codeSlice_at shardCode_ok (i := 98) rfl

theorem code_6755 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6755]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5328, some 5329], srcs := [PTX.Opnd.reg 7431] } } :=
  codeSlice_at shardCode_ok (i := 99) rfl

theorem code_6756 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6756]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5330],
          srcs := [PTX.Opnd.reg 5318, PTX.Opnd.reg 5328, PTX.Opnd.reg 5329] } } :=
  codeSlice_at shardCode_ok (i := 100) rfl

theorem code_6757 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6757]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5331, some 5332], srcs := [PTX.Opnd.reg 7432] } } :=
  codeSlice_at shardCode_ok (i := 101) rfl

theorem code_6758 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6758]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5333],
          srcs := [PTX.Opnd.reg 5321, PTX.Opnd.reg 5331, PTX.Opnd.reg 5332] } } :=
  codeSlice_at shardCode_ok (i := 102) rfl

theorem code_6759 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6759]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5334, some 5335], srcs := [PTX.Opnd.reg 7433] } } :=
  codeSlice_at shardCode_ok (i := 103) rfl

theorem code_6760 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6760]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5336],
          srcs := [PTX.Opnd.reg 5324, PTX.Opnd.reg 5334, PTX.Opnd.reg 5335] } } :=
  codeSlice_at shardCode_ok (i := 104) rfl

theorem code_6761 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6761]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5337, some 5338], srcs := [PTX.Opnd.reg 7434] } } :=
  codeSlice_at shardCode_ok (i := 105) rfl

theorem code_6762 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6762]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5339],
          srcs := [PTX.Opnd.reg 5327, PTX.Opnd.reg 5337, PTX.Opnd.reg 5338] } } :=
  codeSlice_at shardCode_ok (i := 106) rfl

theorem code_6763 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6763]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5340, some 5341], srcs := [PTX.Opnd.reg 7435] } } :=
  codeSlice_at shardCode_ok (i := 107) rfl

theorem code_6764 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6764]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5342],
          srcs := [PTX.Opnd.reg 5330, PTX.Opnd.reg 5340, PTX.Opnd.reg 5341] } } :=
  codeSlice_at shardCode_ok (i := 108) rfl

theorem code_6765 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6765]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5343, some 5344], srcs := [PTX.Opnd.reg 7436] } } :=
  codeSlice_at shardCode_ok (i := 109) rfl

theorem code_6766 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6766]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5345],
          srcs := [PTX.Opnd.reg 5333, PTX.Opnd.reg 5343, PTX.Opnd.reg 5344] } } :=
  codeSlice_at shardCode_ok (i := 110) rfl

theorem code_6767 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6767]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5346, some 5347], srcs := [PTX.Opnd.reg 7437] } } :=
  codeSlice_at shardCode_ok (i := 111) rfl

theorem code_6768 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6768]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5348],
          srcs := [PTX.Opnd.reg 5336, PTX.Opnd.reg 5346, PTX.Opnd.reg 5347] } } :=
  codeSlice_at shardCode_ok (i := 112) rfl

theorem code_6769 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6769]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5349, some 5350], srcs := [PTX.Opnd.reg 7438] } } :=
  codeSlice_at shardCode_ok (i := 113) rfl

theorem code_6770 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6770]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5351],
          srcs := [PTX.Opnd.reg 5339, PTX.Opnd.reg 5349, PTX.Opnd.reg 5350] } } :=
  codeSlice_at shardCode_ok (i := 114) rfl

theorem code_6771 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6771]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5352, some 5353], srcs := [PTX.Opnd.reg 7439] } } :=
  codeSlice_at shardCode_ok (i := 115) rfl

theorem code_6772 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6772]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5354],
          srcs := [PTX.Opnd.reg 5342, PTX.Opnd.reg 5352, PTX.Opnd.reg 5353] } } :=
  codeSlice_at shardCode_ok (i := 116) rfl

theorem code_6773 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6773]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5355, some 5356], srcs := [PTX.Opnd.reg 7440] } } :=
  codeSlice_at shardCode_ok (i := 117) rfl

theorem code_6774 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6774]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5357],
          srcs := [PTX.Opnd.reg 5345, PTX.Opnd.reg 5355, PTX.Opnd.reg 5356] } } :=
  codeSlice_at shardCode_ok (i := 118) rfl

theorem code_6775 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6775]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5358, some 5359], srcs := [PTX.Opnd.reg 7441] } } :=
  codeSlice_at shardCode_ok (i := 119) rfl

theorem code_6776 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6776]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5360],
          srcs := [PTX.Opnd.reg 5348, PTX.Opnd.reg 5358, PTX.Opnd.reg 5359] } } :=
  codeSlice_at shardCode_ok (i := 120) rfl

theorem code_6777 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6777]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5361, some 5362], srcs := [PTX.Opnd.reg 7442] } } :=
  codeSlice_at shardCode_ok (i := 121) rfl

theorem code_6778 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6778]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5363],
          srcs := [PTX.Opnd.reg 5351, PTX.Opnd.reg 5361, PTX.Opnd.reg 5362] } } :=
  codeSlice_at shardCode_ok (i := 122) rfl

theorem code_6779 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6779]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5364, some 5365], srcs := [PTX.Opnd.reg 7443] } } :=
  codeSlice_at shardCode_ok (i := 123) rfl

theorem code_6780 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6780]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5366],
          srcs := [PTX.Opnd.reg 5354, PTX.Opnd.reg 5364, PTX.Opnd.reg 5365] } } :=
  codeSlice_at shardCode_ok (i := 124) rfl

theorem code_6781 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6781]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5367, some 5368], srcs := [PTX.Opnd.reg 7444] } } :=
  codeSlice_at shardCode_ok (i := 125) rfl

theorem code_6782 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6782]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5369],
          srcs := [PTX.Opnd.reg 5357, PTX.Opnd.reg 5367, PTX.Opnd.reg 5368] } } :=
  codeSlice_at shardCode_ok (i := 126) rfl

theorem code_6783 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6783]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5370, some 5371], srcs := [PTX.Opnd.reg 7445] } } :=
  codeSlice_at shardCode_ok (i := 127) rfl

theorem code_6784 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6784]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5372],
          srcs := [PTX.Opnd.reg 5360, PTX.Opnd.reg 5370, PTX.Opnd.reg 5371] } } :=
  codeSlice_at shardCode_ok (i := 128) rfl

theorem code_6785 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6785]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5373, some 5374], srcs := [PTX.Opnd.reg 7446] } } :=
  codeSlice_at shardCode_ok (i := 129) rfl

theorem code_6786 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6786]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5375],
          srcs := [PTX.Opnd.reg 5363, PTX.Opnd.reg 5373, PTX.Opnd.reg 5374] } } :=
  codeSlice_at shardCode_ok (i := 130) rfl

theorem code_6787 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6787]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5376, some 5377], srcs := [PTX.Opnd.reg 7447] } } :=
  codeSlice_at shardCode_ok (i := 131) rfl

theorem code_6788 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6788]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5378],
          srcs := [PTX.Opnd.reg 5366, PTX.Opnd.reg 5376, PTX.Opnd.reg 5377] } } :=
  codeSlice_at shardCode_ok (i := 132) rfl

theorem code_6789 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6789]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5379, some 5380], srcs := [PTX.Opnd.reg 7448] } } :=
  codeSlice_at shardCode_ok (i := 133) rfl

theorem code_6790 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6790]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5381],
          srcs := [PTX.Opnd.reg 5369, PTX.Opnd.reg 5379, PTX.Opnd.reg 5380] } } :=
  codeSlice_at shardCode_ok (i := 134) rfl

theorem code_6791 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6791]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5382, some 5383], srcs := [PTX.Opnd.reg 7449] } } :=
  codeSlice_at shardCode_ok (i := 135) rfl

theorem code_6792 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6792]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5384],
          srcs := [PTX.Opnd.reg 5372, PTX.Opnd.reg 5382, PTX.Opnd.reg 5383] } } :=
  codeSlice_at shardCode_ok (i := 136) rfl

theorem code_6793 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6793]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5385, some 5386], srcs := [PTX.Opnd.reg 7450] } } :=
  codeSlice_at shardCode_ok (i := 137) rfl

theorem code_6794 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6794]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5387],
          srcs := [PTX.Opnd.reg 5375, PTX.Opnd.reg 5385, PTX.Opnd.reg 5386] } } :=
  codeSlice_at shardCode_ok (i := 138) rfl

theorem code_6795 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6795]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5388, some 5389], srcs := [PTX.Opnd.reg 7451] } } :=
  codeSlice_at shardCode_ok (i := 139) rfl

theorem code_6796 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6796]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5390],
          srcs := [PTX.Opnd.reg 5378, PTX.Opnd.reg 5388, PTX.Opnd.reg 5389] } } :=
  codeSlice_at shardCode_ok (i := 140) rfl

theorem code_6797 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6797]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5391, some 5392], srcs := [PTX.Opnd.reg 7452] } } :=
  codeSlice_at shardCode_ok (i := 141) rfl

theorem code_6798 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6798]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5393],
          srcs := [PTX.Opnd.reg 5381, PTX.Opnd.reg 5391, PTX.Opnd.reg 5392] } } :=
  codeSlice_at shardCode_ok (i := 142) rfl

theorem code_6799 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6799]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5394, some 5395], srcs := [PTX.Opnd.reg 7453] } } :=
  codeSlice_at shardCode_ok (i := 143) rfl

theorem code_6800 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6800]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5396],
          srcs := [PTX.Opnd.reg 5384, PTX.Opnd.reg 5394, PTX.Opnd.reg 5395] } } :=
  codeSlice_at shardCode_ok (i := 144) rfl

theorem code_6801 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6801]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5397, some 5398], srcs := [PTX.Opnd.reg 7454] } } :=
  codeSlice_at shardCode_ok (i := 145) rfl

theorem code_6802 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6802]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5399],
          srcs := [PTX.Opnd.reg 5387, PTX.Opnd.reg 5397, PTX.Opnd.reg 5398] } } :=
  codeSlice_at shardCode_ok (i := 146) rfl

theorem code_6803 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6803]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5400, some 5401], srcs := [PTX.Opnd.reg 7455] } } :=
  codeSlice_at shardCode_ok (i := 147) rfl

theorem code_6804 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6804]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5402],
          srcs := [PTX.Opnd.reg 5390, PTX.Opnd.reg 5400, PTX.Opnd.reg 5401] } } :=
  codeSlice_at shardCode_ok (i := 148) rfl

theorem code_6805 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6805]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5403, some 5404], srcs := [PTX.Opnd.reg 7456] } } :=
  codeSlice_at shardCode_ok (i := 149) rfl

theorem code_6806 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6806]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5405],
          srcs := [PTX.Opnd.reg 5393, PTX.Opnd.reg 5403, PTX.Opnd.reg 5404] } } :=
  codeSlice_at shardCode_ok (i := 150) rfl

theorem code_6807 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6807]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5406, some 5407], srcs := [PTX.Opnd.reg 7457] } } :=
  codeSlice_at shardCode_ok (i := 151) rfl

theorem code_6808 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6808]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5408],
          srcs := [PTX.Opnd.reg 5396, PTX.Opnd.reg 5406, PTX.Opnd.reg 5407] } } :=
  codeSlice_at shardCode_ok (i := 152) rfl

theorem code_6809 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6809]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5409, some 5410], srcs := [PTX.Opnd.reg 7458] } } :=
  codeSlice_at shardCode_ok (i := 153) rfl

theorem code_6810 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6810]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5411],
          srcs := [PTX.Opnd.reg 5399, PTX.Opnd.reg 5409, PTX.Opnd.reg 5410] } } :=
  codeSlice_at shardCode_ok (i := 154) rfl

theorem code_6811 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6811]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5412, some 5413], srcs := [PTX.Opnd.reg 7459] } } :=
  codeSlice_at shardCode_ok (i := 155) rfl

theorem code_6812 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6812]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5414],
          srcs := [PTX.Opnd.reg 5402, PTX.Opnd.reg 5412, PTX.Opnd.reg 5413] } } :=
  codeSlice_at shardCode_ok (i := 156) rfl

theorem code_6813 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6813]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5415, some 5416], srcs := [PTX.Opnd.reg 7460] } } :=
  codeSlice_at shardCode_ok (i := 157) rfl

theorem code_6814 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6814]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5417],
          srcs := [PTX.Opnd.reg 5405, PTX.Opnd.reg 5415, PTX.Opnd.reg 5416] } } :=
  codeSlice_at shardCode_ok (i := 158) rfl

theorem code_6815 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6815]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5418, some 5419], srcs := [PTX.Opnd.reg 7461] } } :=
  codeSlice_at shardCode_ok (i := 159) rfl

theorem code_6816 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6816]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5420],
          srcs := [PTX.Opnd.reg 5408, PTX.Opnd.reg 5418, PTX.Opnd.reg 5419] } } :=
  codeSlice_at shardCode_ok (i := 160) rfl

theorem code_6817 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6817]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5421, some 5422], srcs := [PTX.Opnd.reg 7462] } } :=
  codeSlice_at shardCode_ok (i := 161) rfl

theorem code_6818 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6818]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5423],
          srcs := [PTX.Opnd.reg 5411, PTX.Opnd.reg 5421, PTX.Opnd.reg 5422] } } :=
  codeSlice_at shardCode_ok (i := 162) rfl

theorem code_6819 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6819]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5424, some 5425], srcs := [PTX.Opnd.reg 7463] } } :=
  codeSlice_at shardCode_ok (i := 163) rfl

theorem code_6820 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6820]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5426],
          srcs := [PTX.Opnd.reg 5414, PTX.Opnd.reg 5424, PTX.Opnd.reg 5425] } } :=
  codeSlice_at shardCode_ok (i := 164) rfl

theorem code_6821 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6821]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5427, some 5428], srcs := [PTX.Opnd.reg 7464] } } :=
  codeSlice_at shardCode_ok (i := 165) rfl

theorem code_6822 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6822]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5429],
          srcs := [PTX.Opnd.reg 5417, PTX.Opnd.reg 5427, PTX.Opnd.reg 5428] } } :=
  codeSlice_at shardCode_ok (i := 166) rfl

theorem code_6823 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6823]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5430, some 5431], srcs := [PTX.Opnd.reg 7465] } } :=
  codeSlice_at shardCode_ok (i := 167) rfl

theorem code_6824 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6824]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5432],
          srcs := [PTX.Opnd.reg 5420, PTX.Opnd.reg 5430, PTX.Opnd.reg 5431] } } :=
  codeSlice_at shardCode_ok (i := 168) rfl

theorem code_6825 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6825]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5433, some 5434], srcs := [PTX.Opnd.reg 7466] } } :=
  codeSlice_at shardCode_ok (i := 169) rfl

theorem code_6826 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6826]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5435],
          srcs := [PTX.Opnd.reg 5423, PTX.Opnd.reg 5433, PTX.Opnd.reg 5434] } } :=
  codeSlice_at shardCode_ok (i := 170) rfl

theorem code_6827 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6827]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5436, some 5437], srcs := [PTX.Opnd.reg 7467] } } :=
  codeSlice_at shardCode_ok (i := 171) rfl

theorem code_6828 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6828]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5438],
          srcs := [PTX.Opnd.reg 5426, PTX.Opnd.reg 5436, PTX.Opnd.reg 5437] } } :=
  codeSlice_at shardCode_ok (i := 172) rfl

theorem code_6829 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6829]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5439, some 5440], srcs := [PTX.Opnd.reg 7468] } } :=
  codeSlice_at shardCode_ok (i := 173) rfl

theorem code_6830 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6830]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5441],
          srcs := [PTX.Opnd.reg 5429, PTX.Opnd.reg 5439, PTX.Opnd.reg 5440] } } :=
  codeSlice_at shardCode_ok (i := 174) rfl

theorem code_6831 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6831]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5442, some 5443], srcs := [PTX.Opnd.reg 7469] } } :=
  codeSlice_at shardCode_ok (i := 175) rfl

theorem code_6832 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6832]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5444],
          srcs := [PTX.Opnd.reg 5432, PTX.Opnd.reg 5442, PTX.Opnd.reg 5443] } } :=
  codeSlice_at shardCode_ok (i := 176) rfl

theorem code_6833 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6833]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5445, some 5446], srcs := [PTX.Opnd.reg 7470] } } :=
  codeSlice_at shardCode_ok (i := 177) rfl

theorem code_6834 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6834]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5447],
          srcs := [PTX.Opnd.reg 5435, PTX.Opnd.reg 5445, PTX.Opnd.reg 5446] } } :=
  codeSlice_at shardCode_ok (i := 178) rfl

theorem code_6835 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6835]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5448, some 5449], srcs := [PTX.Opnd.reg 7471] } } :=
  codeSlice_at shardCode_ok (i := 179) rfl

theorem code_6836 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6836]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5450],
          srcs := [PTX.Opnd.reg 5438, PTX.Opnd.reg 5448, PTX.Opnd.reg 5449] } } :=
  codeSlice_at shardCode_ok (i := 180) rfl

theorem code_6837 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6837]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5451, some 5452], srcs := [PTX.Opnd.reg 7472] } } :=
  codeSlice_at shardCode_ok (i := 181) rfl

theorem code_6838 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6838]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5453],
          srcs := [PTX.Opnd.reg 5441, PTX.Opnd.reg 5451, PTX.Opnd.reg 5452] } } :=
  codeSlice_at shardCode_ok (i := 182) rfl

theorem code_6839 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6839]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5454, some 5455], srcs := [PTX.Opnd.reg 7473] } } :=
  codeSlice_at shardCode_ok (i := 183) rfl

theorem code_6840 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6840]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5456],
          srcs := [PTX.Opnd.reg 5444, PTX.Opnd.reg 5454, PTX.Opnd.reg 5455] } } :=
  codeSlice_at shardCode_ok (i := 184) rfl

theorem code_6841 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6841]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5457, some 5458], srcs := [PTX.Opnd.reg 7474] } } :=
  codeSlice_at shardCode_ok (i := 185) rfl

theorem code_6842 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6842]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5459],
          srcs := [PTX.Opnd.reg 5447, PTX.Opnd.reg 5457, PTX.Opnd.reg 5458] } } :=
  codeSlice_at shardCode_ok (i := 186) rfl

theorem code_6843 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6843]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5460, some 5461], srcs := [PTX.Opnd.reg 7475] } } :=
  codeSlice_at shardCode_ok (i := 187) rfl

theorem code_6844 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6844]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5462],
          srcs := [PTX.Opnd.reg 5450, PTX.Opnd.reg 5460, PTX.Opnd.reg 5461] } } :=
  codeSlice_at shardCode_ok (i := 188) rfl

theorem code_6845 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6845]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5463, some 5464], srcs := [PTX.Opnd.reg 7476] } } :=
  codeSlice_at shardCode_ok (i := 189) rfl

theorem code_6846 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6846]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5465],
          srcs := [PTX.Opnd.reg 5453, PTX.Opnd.reg 5463, PTX.Opnd.reg 5464] } } :=
  codeSlice_at shardCode_ok (i := 190) rfl

theorem code_6847 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6847]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5466, some 5467], srcs := [PTX.Opnd.reg 7477] } } :=
  codeSlice_at shardCode_ok (i := 191) rfl

theorem code_6848 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6848]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5468],
          srcs := [PTX.Opnd.reg 5456, PTX.Opnd.reg 5466, PTX.Opnd.reg 5467] } } :=
  codeSlice_at shardCode_ok (i := 192) rfl

theorem code_6849 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6849]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5469, some 5470], srcs := [PTX.Opnd.reg 7478] } } :=
  codeSlice_at shardCode_ok (i := 193) rfl

theorem code_6850 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6850]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5471],
          srcs := [PTX.Opnd.reg 5459, PTX.Opnd.reg 5469, PTX.Opnd.reg 5470] } } :=
  codeSlice_at shardCode_ok (i := 194) rfl

theorem code_6851 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6851]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5472, some 5473], srcs := [PTX.Opnd.reg 7479] } } :=
  codeSlice_at shardCode_ok (i := 195) rfl

theorem code_6852 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6852]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5474],
          srcs := [PTX.Opnd.reg 5462, PTX.Opnd.reg 5472, PTX.Opnd.reg 5473] } } :=
  codeSlice_at shardCode_ok (i := 196) rfl

theorem code_6853 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6853]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5475, some 5476], srcs := [PTX.Opnd.reg 7480] } } :=
  codeSlice_at shardCode_ok (i := 197) rfl

theorem code_6854 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6854]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5477],
          srcs := [PTX.Opnd.reg 5465, PTX.Opnd.reg 5475, PTX.Opnd.reg 5476] } } :=
  codeSlice_at shardCode_ok (i := 198) rfl

theorem code_6855 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6855]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5478, some 5479], srcs := [PTX.Opnd.reg 7481] } } :=
  codeSlice_at shardCode_ok (i := 199) rfl

theorem code_6856 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6856]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5480],
          srcs := [PTX.Opnd.reg 5468, PTX.Opnd.reg 5478, PTX.Opnd.reg 5479] } } :=
  codeSlice_at shardCode_ok (i := 200) rfl

theorem code_6857 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6857]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5481, some 5482], srcs := [PTX.Opnd.reg 7482] } } :=
  codeSlice_at shardCode_ok (i := 201) rfl

theorem code_6858 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6858]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5483],
          srcs := [PTX.Opnd.reg 5471, PTX.Opnd.reg 5481, PTX.Opnd.reg 5482] } } :=
  codeSlice_at shardCode_ok (i := 202) rfl

theorem code_6859 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6859]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5484, some 5485], srcs := [PTX.Opnd.reg 7483] } } :=
  codeSlice_at shardCode_ok (i := 203) rfl

theorem code_6860 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6860]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5486],
          srcs := [PTX.Opnd.reg 5474, PTX.Opnd.reg 5484, PTX.Opnd.reg 5485] } } :=
  codeSlice_at shardCode_ok (i := 204) rfl

theorem code_6861 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6861]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5487, some 5488], srcs := [PTX.Opnd.reg 7484] } } :=
  codeSlice_at shardCode_ok (i := 205) rfl

theorem code_6862 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6862]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5489],
          srcs := [PTX.Opnd.reg 5477, PTX.Opnd.reg 5487, PTX.Opnd.reg 5488] } } :=
  codeSlice_at shardCode_ok (i := 206) rfl

theorem code_6863 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6863]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5490, some 5491], srcs := [PTX.Opnd.reg 7485] } } :=
  codeSlice_at shardCode_ok (i := 207) rfl

theorem code_6864 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6864]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5492],
          srcs := [PTX.Opnd.reg 5480, PTX.Opnd.reg 5490, PTX.Opnd.reg 5491] } } :=
  codeSlice_at shardCode_ok (i := 208) rfl

theorem code_6865 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6865]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5493, some 5494], srcs := [PTX.Opnd.reg 7486] } } :=
  codeSlice_at shardCode_ok (i := 209) rfl

theorem code_6866 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6866]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5495],
          srcs := [PTX.Opnd.reg 5483, PTX.Opnd.reg 5493, PTX.Opnd.reg 5494] } } :=
  codeSlice_at shardCode_ok (i := 210) rfl

theorem code_6867 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6867]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5496, some 5497], srcs := [PTX.Opnd.reg 7487] } } :=
  codeSlice_at shardCode_ok (i := 211) rfl

theorem code_6868 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6868]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5498],
          srcs := [PTX.Opnd.reg 5486, PTX.Opnd.reg 5496, PTX.Opnd.reg 5497] } } :=
  codeSlice_at shardCode_ok (i := 212) rfl

theorem code_6869 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6869]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5499, some 5500], srcs := [PTX.Opnd.reg 7488] } } :=
  codeSlice_at shardCode_ok (i := 213) rfl

theorem code_6870 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6870]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5501],
          srcs := [PTX.Opnd.reg 5489, PTX.Opnd.reg 5499, PTX.Opnd.reg 5500] } } :=
  codeSlice_at shardCode_ok (i := 214) rfl

theorem code_6871 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6871]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5502, some 5503], srcs := [PTX.Opnd.reg 7489] } } :=
  codeSlice_at shardCode_ok (i := 215) rfl

theorem code_6872 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6872]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5504],
          srcs := [PTX.Opnd.reg 5492, PTX.Opnd.reg 5502, PTX.Opnd.reg 5503] } } :=
  codeSlice_at shardCode_ok (i := 216) rfl

theorem code_6873 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6873]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5505, some 5506], srcs := [PTX.Opnd.reg 7490] } } :=
  codeSlice_at shardCode_ok (i := 217) rfl

theorem code_6874 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6874]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5507],
          srcs := [PTX.Opnd.reg 5495, PTX.Opnd.reg 5505, PTX.Opnd.reg 5506] } } :=
  codeSlice_at shardCode_ok (i := 218) rfl

theorem code_6875 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6875]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5508], srcs := [PTX.Opnd.reg 5498, PTX.Opnd.reg 5501] } } :=
  codeSlice_at shardCode_ok (i := 219) rfl

theorem code_6876 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6876]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5509],
          srcs := [PTX.Opnd.reg 5508, PTX.Opnd.reg 5504, PTX.Opnd.reg 5507] } } :=
  codeSlice_at shardCode_ok (i := 220) rfl

theorem code_6877 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6877]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.setp (PTX.FCmp.unord (PTX.Cmp.ne)) none,
          ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [], cmpTy := none, rnd := none,
          mode := PTX.FMode.ieee, ftz := false, sat := false, relu := false, oob := false,
          nanMod := false, xorsign := false, absMod := false, dsts := [some 645],
          srcs := [PTX.Opnd.reg 5509, PTX.Opnd.f32imm 4286578688] } } :=
  codeSlice_at shardCode_ok (i := 221) rfl

theorem code_6878 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6878]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 5510],
          srcs := [PTX.Opnd.reg 5509, PTX.Opnd.f32imm 0, PTX.Opnd.reg 645] } } :=
  codeSlice_at shardCode_ok (i := 222) rfl

theorem code_6879 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6879]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5511], srcs := [PTX.Opnd.reg 7255, PTX.Opnd.reg 5510] } } :=
  codeSlice_at shardCode_ok (i := 223) rfl

theorem code_6880 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6880]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5512], srcs := [PTX.Opnd.reg 7133, PTX.Opnd.reg 5511] } } :=
  codeSlice_at shardCode_ok (i := 224) rfl

theorem code_6881 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6881]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5513], srcs := [PTX.Opnd.reg 5512] } } :=
  codeSlice_at shardCode_ok (i := 225) rfl

theorem code_6882 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6882]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.setp (PTX.FCmp.ord (PTX.Cmp.ge)) none,
          ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [], cmpTy := none, rnd := none,
          mode := PTX.FMode.ieee, ftz := false, sat := false, relu := false, oob := false,
          nanMod := false, xorsign := false, absMod := false, dsts := [some 646],
          srcs := [PTX.Opnd.reg 5512, PTX.Opnd.f32imm 3238002688] } } :=
  codeSlice_at shardCode_ok (i := 226) rfl

theorem code_6883 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6883]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 7256],
          srcs := [PTX.Opnd.reg 7255, PTX.Opnd.reg 5509, PTX.Opnd.reg 646] } } :=
  codeSlice_at shardCode_ok (i := 227) rfl

theorem code_6884 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6884]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 5514],
          srcs := [PTX.Opnd.reg 7255, PTX.Opnd.reg 5510, PTX.Opnd.reg 646] } } :=
  codeSlice_at shardCode_ok (i := 228) rfl

theorem code_6885 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6885]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 1492],
          srcs := [PTX.Opnd.f32imm 1065353216, PTX.Opnd.reg 5513, PTX.Opnd.reg 646] } } :=
  codeSlice_at shardCode_ok (i := 229) rfl

theorem code_6886 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6886]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5515], srcs := [PTX.Opnd.reg 5177, PTX.Opnd.imm 127] } } :=
  codeSlice_at shardCode_ok (i := 230) rfl

theorem code_6887 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6887]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5516], srcs := [PTX.Opnd.reg 5176, PTX.Opnd.reg 5515] } } :=
  codeSlice_at shardCode_ok (i := 231) rfl

theorem code_6888 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6888]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 5517], srcs := [PTX.Opnd.reg 5516, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 232) rfl

theorem code_6889 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6889]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 5518], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 5517] } } :=
  codeSlice_at shardCode_ok (i := 233) rfl

theorem code_6890 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6890]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 5518 32, off := 368 }, dsts := [],
          srcs := [PTX.Opnd.reg 1492], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 234) rfl

theorem code_6891 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6891]? = some
    { guard := none, op := PTX.Op.barArrive (PTX.Opnd.reg 5127) (PTX.Opnd.imm 64) true } :=
  codeSlice_at shardCode_ok (i := 235) rfl

theorem code_6892 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6892]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5519], srcs := [PTX.Opnd.reg 5514, PTX.Opnd.reg 1230] } } :=
  codeSlice_at shardCode_ok (i := 236) rfl

theorem code_6893 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6893]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8691],
          srcs := [PTX.Opnd.reg 5519, PTX.Opnd.reg 5519] } } :=
  codeSlice_at shardCode_ok (i := 237) rfl

theorem code_6894 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6894]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8693],
          srcs := [PTX.Opnd.reg 8690, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 238) rfl

theorem code_6895 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6895]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5520, some 5521], srcs := [PTX.Opnd.reg 8693] } } :=
  codeSlice_at shardCode_ok (i := 239) rfl

theorem code_6896 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6896]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8694],
          srcs := [PTX.Opnd.reg 8689, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 240) rfl

theorem code_6897 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6897]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5522, some 5523], srcs := [PTX.Opnd.reg 8694] } } :=
  codeSlice_at shardCode_ok (i := 241) rfl

theorem code_6898 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6898]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8695],
          srcs := [PTX.Opnd.reg 8688, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 242) rfl

theorem code_6899 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6899]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5524, some 5525], srcs := [PTX.Opnd.reg 8695] } } :=
  codeSlice_at shardCode_ok (i := 243) rfl

theorem code_6900 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6900]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8696],
          srcs := [PTX.Opnd.reg 8687, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 244) rfl

theorem code_6901 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6901]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5526, some 5527], srcs := [PTX.Opnd.reg 8696] } } :=
  codeSlice_at shardCode_ok (i := 245) rfl

theorem code_6902 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6902]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8697],
          srcs := [PTX.Opnd.reg 7431, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 246) rfl

theorem code_6903 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6903]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5528, some 5529], srcs := [PTX.Opnd.reg 8697] } } :=
  codeSlice_at shardCode_ok (i := 247) rfl

theorem code_6904 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6904]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8698],
          srcs := [PTX.Opnd.reg 7432, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 248) rfl

theorem code_6905 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6905]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5530, some 5531], srcs := [PTX.Opnd.reg 8698] } } :=
  codeSlice_at shardCode_ok (i := 249) rfl

theorem code_6906 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6906]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8699],
          srcs := [PTX.Opnd.reg 7433, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 250) rfl

theorem code_6907 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6907]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5532, some 5533], srcs := [PTX.Opnd.reg 8699] } } :=
  codeSlice_at shardCode_ok (i := 251) rfl

theorem code_6908 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6908]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8700],
          srcs := [PTX.Opnd.reg 7434, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 252) rfl

theorem code_6909 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6909]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5534, some 5535], srcs := [PTX.Opnd.reg 8700] } } :=
  codeSlice_at shardCode_ok (i := 253) rfl

theorem code_6910 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6910]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8701],
          srcs := [PTX.Opnd.reg 7435, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 254) rfl

theorem code_6911 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6911]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5536, some 5537], srcs := [PTX.Opnd.reg 8701] } } :=
  codeSlice_at shardCode_ok (i := 255) rfl

theorem code_6912 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6912]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8702],
          srcs := [PTX.Opnd.reg 7436, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 256) rfl

theorem code_6913 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6913]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5538, some 5539], srcs := [PTX.Opnd.reg 8702] } } :=
  codeSlice_at shardCode_ok (i := 257) rfl

theorem code_6914 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6914]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8703],
          srcs := [PTX.Opnd.reg 7437, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 258) rfl

theorem code_6915 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6915]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5540, some 5541], srcs := [PTX.Opnd.reg 8703] } } :=
  codeSlice_at shardCode_ok (i := 259) rfl

theorem code_6916 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6916]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8704],
          srcs := [PTX.Opnd.reg 7438, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 260) rfl

theorem code_6917 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6917]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5542, some 5543], srcs := [PTX.Opnd.reg 8704] } } :=
  codeSlice_at shardCode_ok (i := 261) rfl

theorem code_6918 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6918]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8705],
          srcs := [PTX.Opnd.reg 7439, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 262) rfl

theorem code_6919 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6919]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5544, some 5545], srcs := [PTX.Opnd.reg 8705] } } :=
  codeSlice_at shardCode_ok (i := 263) rfl

theorem code_6920 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6920]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8706],
          srcs := [PTX.Opnd.reg 7440, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 264) rfl

theorem code_6921 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6921]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5546, some 5547], srcs := [PTX.Opnd.reg 8706] } } :=
  codeSlice_at shardCode_ok (i := 265) rfl

theorem code_6922 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6922]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8707],
          srcs := [PTX.Opnd.reg 7441, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 266) rfl

theorem code_6923 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6923]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5548, some 5549], srcs := [PTX.Opnd.reg 8707] } } :=
  codeSlice_at shardCode_ok (i := 267) rfl

theorem code_6924 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6924]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8708],
          srcs := [PTX.Opnd.reg 7442, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 268) rfl

theorem code_6925 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6925]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5550, some 5551], srcs := [PTX.Opnd.reg 8708] } } :=
  codeSlice_at shardCode_ok (i := 269) rfl

theorem code_6926 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6926]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8709],
          srcs := [PTX.Opnd.reg 7443, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 270) rfl

theorem code_6927 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6927]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5552, some 5553], srcs := [PTX.Opnd.reg 8709] } } :=
  codeSlice_at shardCode_ok (i := 271) rfl

theorem code_6928 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6928]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8710],
          srcs := [PTX.Opnd.reg 7444, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 272) rfl

theorem code_6929 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6929]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5554, some 5555], srcs := [PTX.Opnd.reg 8710] } } :=
  codeSlice_at shardCode_ok (i := 273) rfl

theorem code_6930 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6930]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8711],
          srcs := [PTX.Opnd.reg 7445, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 274) rfl

theorem code_6931 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6931]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5556, some 5557], srcs := [PTX.Opnd.reg 8711] } } :=
  codeSlice_at shardCode_ok (i := 275) rfl

theorem code_6932 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6932]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8712],
          srcs := [PTX.Opnd.reg 7446, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 276) rfl

theorem code_6933 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6933]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5558, some 5559], srcs := [PTX.Opnd.reg 8712] } } :=
  codeSlice_at shardCode_ok (i := 277) rfl

theorem code_6934 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6934]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8713],
          srcs := [PTX.Opnd.reg 7447, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 278) rfl

theorem code_6935 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6935]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5560, some 5561], srcs := [PTX.Opnd.reg 8713] } } :=
  codeSlice_at shardCode_ok (i := 279) rfl

theorem code_6936 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6936]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8714],
          srcs := [PTX.Opnd.reg 7448, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 280) rfl

theorem code_6937 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6937]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5562, some 5563], srcs := [PTX.Opnd.reg 8714] } } :=
  codeSlice_at shardCode_ok (i := 281) rfl

theorem code_6938 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6938]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8715],
          srcs := [PTX.Opnd.reg 7449, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 282) rfl

theorem code_6939 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6939]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5564, some 5565], srcs := [PTX.Opnd.reg 8715] } } :=
  codeSlice_at shardCode_ok (i := 283) rfl

theorem code_6940 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6940]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8716],
          srcs := [PTX.Opnd.reg 7450, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 284) rfl

theorem code_6941 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6941]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5566, some 5567], srcs := [PTX.Opnd.reg 8716] } } :=
  codeSlice_at shardCode_ok (i := 285) rfl

theorem code_6942 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6942]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8717],
          srcs := [PTX.Opnd.reg 7451, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 286) rfl

theorem code_6943 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6943]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5568, some 5569], srcs := [PTX.Opnd.reg 8717] } } :=
  codeSlice_at shardCode_ok (i := 287) rfl

theorem code_6944 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6944]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8718],
          srcs := [PTX.Opnd.reg 7452, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 288) rfl

theorem code_6945 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6945]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5570, some 5571], srcs := [PTX.Opnd.reg 8718] } } :=
  codeSlice_at shardCode_ok (i := 289) rfl

theorem code_6946 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6946]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8719],
          srcs := [PTX.Opnd.reg 7453, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 290) rfl

theorem code_6947 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6947]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5572, some 5573], srcs := [PTX.Opnd.reg 8719] } } :=
  codeSlice_at shardCode_ok (i := 291) rfl

theorem code_6948 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6948]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8720],
          srcs := [PTX.Opnd.reg 7454, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 292) rfl

theorem code_6949 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6949]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5574, some 5575], srcs := [PTX.Opnd.reg 8720] } } :=
  codeSlice_at shardCode_ok (i := 293) rfl

theorem code_6950 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6950]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8721],
          srcs := [PTX.Opnd.reg 7455, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 294) rfl

theorem code_6951 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6951]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5576, some 5577], srcs := [PTX.Opnd.reg 8721] } } :=
  codeSlice_at shardCode_ok (i := 295) rfl

theorem code_6952 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6952]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8722],
          srcs := [PTX.Opnd.reg 7456, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 296) rfl

theorem code_6953 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6953]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5578, some 5579], srcs := [PTX.Opnd.reg 8722] } } :=
  codeSlice_at shardCode_ok (i := 297) rfl

theorem code_6954 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6954]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8723],
          srcs := [PTX.Opnd.reg 7457, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 298) rfl

theorem code_6955 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6955]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5580, some 5581], srcs := [PTX.Opnd.reg 8723] } } :=
  codeSlice_at shardCode_ok (i := 299) rfl

theorem code_6956 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6956]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8724],
          srcs := [PTX.Opnd.reg 7458, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 300) rfl

theorem code_6957 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6957]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5582, some 5583], srcs := [PTX.Opnd.reg 8724] } } :=
  codeSlice_at shardCode_ok (i := 301) rfl

theorem code_6958 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6958]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8725],
          srcs := [PTX.Opnd.reg 7459, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 302) rfl

theorem code_6959 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6959]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5584, some 5585], srcs := [PTX.Opnd.reg 8725] } } :=
  codeSlice_at shardCode_ok (i := 303) rfl

theorem code_6960 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6960]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8726],
          srcs := [PTX.Opnd.reg 7460, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 304) rfl

theorem code_6961 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6961]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5586, some 5587], srcs := [PTX.Opnd.reg 8726] } } :=
  codeSlice_at shardCode_ok (i := 305) rfl

theorem code_6962 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6962]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8727],
          srcs := [PTX.Opnd.reg 7461, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 306) rfl

theorem code_6963 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6963]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5588, some 5589], srcs := [PTX.Opnd.reg 8727] } } :=
  codeSlice_at shardCode_ok (i := 307) rfl

theorem code_6964 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6964]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8728],
          srcs := [PTX.Opnd.reg 7462, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 308) rfl

theorem code_6965 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6965]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5590, some 5591], srcs := [PTX.Opnd.reg 8728] } } :=
  codeSlice_at shardCode_ok (i := 309) rfl

theorem code_6966 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6966]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8729],
          srcs := [PTX.Opnd.reg 7463, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 310) rfl

theorem code_6967 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6967]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5592, some 5593], srcs := [PTX.Opnd.reg 8729] } } :=
  codeSlice_at shardCode_ok (i := 311) rfl

theorem code_6968 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6968]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8730],
          srcs := [PTX.Opnd.reg 7464, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 312) rfl

theorem code_6969 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6969]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5594, some 5595], srcs := [PTX.Opnd.reg 8730] } } :=
  codeSlice_at shardCode_ok (i := 313) rfl

theorem code_6970 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6970]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8731],
          srcs := [PTX.Opnd.reg 7465, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 314) rfl

theorem code_6971 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6971]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5596, some 5597], srcs := [PTX.Opnd.reg 8731] } } :=
  codeSlice_at shardCode_ok (i := 315) rfl

theorem code_6972 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6972]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8732],
          srcs := [PTX.Opnd.reg 7466, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 316) rfl

theorem code_6973 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6973]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5598, some 5599], srcs := [PTX.Opnd.reg 8732] } } :=
  codeSlice_at shardCode_ok (i := 317) rfl

theorem code_6974 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6974]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8733],
          srcs := [PTX.Opnd.reg 7467, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 318) rfl

theorem code_6975 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6975]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5600, some 5601], srcs := [PTX.Opnd.reg 8733] } } :=
  codeSlice_at shardCode_ok (i := 319) rfl

theorem code_6976 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6976]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8734],
          srcs := [PTX.Opnd.reg 7468, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 320) rfl

theorem code_6977 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6977]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5602, some 5603], srcs := [PTX.Opnd.reg 8734] } } :=
  codeSlice_at shardCode_ok (i := 321) rfl

theorem code_6978 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6978]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8735],
          srcs := [PTX.Opnd.reg 7469, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 322) rfl

theorem code_6979 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6979]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5604, some 5605], srcs := [PTX.Opnd.reg 8735] } } :=
  codeSlice_at shardCode_ok (i := 323) rfl

theorem code_6980 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6980]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8736],
          srcs := [PTX.Opnd.reg 7470, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 324) rfl

theorem code_6981 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6981]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5606, some 5607], srcs := [PTX.Opnd.reg 8736] } } :=
  codeSlice_at shardCode_ok (i := 325) rfl

theorem code_6982 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6982]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8737],
          srcs := [PTX.Opnd.reg 7471, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 326) rfl

theorem code_6983 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6983]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5608, some 5609], srcs := [PTX.Opnd.reg 8737] } } :=
  codeSlice_at shardCode_ok (i := 327) rfl

theorem code_6984 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6984]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8738],
          srcs := [PTX.Opnd.reg 7472, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 328) rfl

theorem code_6985 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6985]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5610, some 5611], srcs := [PTX.Opnd.reg 8738] } } :=
  codeSlice_at shardCode_ok (i := 329) rfl

theorem code_6986 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6986]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8739],
          srcs := [PTX.Opnd.reg 7473, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 330) rfl

theorem code_6987 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6987]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5612, some 5613], srcs := [PTX.Opnd.reg 8739] } } :=
  codeSlice_at shardCode_ok (i := 331) rfl

theorem code_6988 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6988]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8740],
          srcs := [PTX.Opnd.reg 7474, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 332) rfl

theorem code_6989 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6989]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5614, some 5615], srcs := [PTX.Opnd.reg 8740] } } :=
  codeSlice_at shardCode_ok (i := 333) rfl

theorem code_6990 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6990]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8741],
          srcs := [PTX.Opnd.reg 7475, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 334) rfl

theorem code_6991 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6991]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5616, some 5617], srcs := [PTX.Opnd.reg 8741] } } :=
  codeSlice_at shardCode_ok (i := 335) rfl

theorem code_6992 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6992]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8742],
          srcs := [PTX.Opnd.reg 7476, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 336) rfl

theorem code_6993 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6993]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5618, some 5619], srcs := [PTX.Opnd.reg 8742] } } :=
  codeSlice_at shardCode_ok (i := 337) rfl

theorem code_6994 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6994]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8743],
          srcs := [PTX.Opnd.reg 7477, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 338) rfl

theorem code_6995 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6995]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5620, some 5621], srcs := [PTX.Opnd.reg 8743] } } :=
  codeSlice_at shardCode_ok (i := 339) rfl

theorem code_6996 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6996]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8744],
          srcs := [PTX.Opnd.reg 7478, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 340) rfl

theorem code_6997 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6997]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5622, some 5623], srcs := [PTX.Opnd.reg 8744] } } :=
  codeSlice_at shardCode_ok (i := 341) rfl

theorem code_6998 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6998]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8745],
          srcs := [PTX.Opnd.reg 7479, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 342) rfl

theorem code_6999 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[6999]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5624, some 5625], srcs := [PTX.Opnd.reg 8745] } } :=
  codeSlice_at shardCode_ok (i := 343) rfl

theorem code_7000 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7000]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8746],
          srcs := [PTX.Opnd.reg 7480, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 344) rfl

theorem code_7001 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7001]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5626, some 5627], srcs := [PTX.Opnd.reg 8746] } } :=
  codeSlice_at shardCode_ok (i := 345) rfl

theorem code_7002 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7002]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8747],
          srcs := [PTX.Opnd.reg 7481, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 346) rfl

theorem code_7003 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7003]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5628, some 5629], srcs := [PTX.Opnd.reg 8747] } } :=
  codeSlice_at shardCode_ok (i := 347) rfl

theorem code_7004 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7004]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8748],
          srcs := [PTX.Opnd.reg 7482, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 348) rfl

theorem code_7005 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7005]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5630, some 5631], srcs := [PTX.Opnd.reg 8748] } } :=
  codeSlice_at shardCode_ok (i := 349) rfl

theorem code_7006 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7006]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8749],
          srcs := [PTX.Opnd.reg 7483, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 350) rfl

theorem code_7007 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7007]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5632, some 5633], srcs := [PTX.Opnd.reg 8749] } } :=
  codeSlice_at shardCode_ok (i := 351) rfl

theorem code_7008 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7008]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8750],
          srcs := [PTX.Opnd.reg 7484, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 352) rfl

theorem code_7009 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7009]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5634, some 5635], srcs := [PTX.Opnd.reg 8750] } } :=
  codeSlice_at shardCode_ok (i := 353) rfl

theorem code_7010 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7010]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8751],
          srcs := [PTX.Opnd.reg 7485, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 354) rfl

theorem code_7011 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7011]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5636, some 5637], srcs := [PTX.Opnd.reg 8751] } } :=
  codeSlice_at shardCode_ok (i := 355) rfl

theorem code_7012 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7012]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8752],
          srcs := [PTX.Opnd.reg 7486, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 356) rfl

theorem code_7013 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7013]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5638, some 5639], srcs := [PTX.Opnd.reg 8752] } } :=
  codeSlice_at shardCode_ok (i := 357) rfl

theorem code_7014 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7014]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8753],
          srcs := [PTX.Opnd.reg 7487, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 358) rfl

theorem code_7015 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7015]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5640, some 5641], srcs := [PTX.Opnd.reg 8753] } } :=
  codeSlice_at shardCode_ok (i := 359) rfl

theorem code_7016 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7016]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8754],
          srcs := [PTX.Opnd.reg 7488, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 360) rfl

theorem code_7017 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7017]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5642, some 5643], srcs := [PTX.Opnd.reg 8754] } } :=
  codeSlice_at shardCode_ok (i := 361) rfl

theorem code_7018 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7018]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8755],
          srcs := [PTX.Opnd.reg 7489, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 362) rfl

theorem code_7019 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7019]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5644, some 5645], srcs := [PTX.Opnd.reg 8755] } } :=
  codeSlice_at shardCode_ok (i := 363) rfl

theorem code_7020 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7020]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8756],
          srcs := [PTX.Opnd.reg 7490, PTX.Opnd.reg 8692, PTX.Opnd.reg 8691] } } :=
  codeSlice_at shardCode_ok (i := 364) rfl

theorem code_7021 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7021]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5646, some 5647], srcs := [PTX.Opnd.reg 8756] } } :=
  codeSlice_at shardCode_ok (i := 365) rfl

theorem code_7022 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7022]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1493], srcs := [PTX.Opnd.reg 5520] } } :=
  codeSlice_at shardCode_ok (i := 366) rfl

theorem code_7023 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7023]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1494], srcs := [PTX.Opnd.reg 5521] } } :=
  codeSlice_at shardCode_ok (i := 367) rfl

theorem code_7024 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7024]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1495], srcs := [PTX.Opnd.reg 5522] } } :=
  codeSlice_at shardCode_ok (i := 368) rfl

theorem code_7025 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7025]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1496], srcs := [PTX.Opnd.reg 5523] } } :=
  codeSlice_at shardCode_ok (i := 369) rfl

theorem code_7026 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7026]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1497], srcs := [PTX.Opnd.reg 5524] } } :=
  codeSlice_at shardCode_ok (i := 370) rfl

theorem code_7027 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7027]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1498], srcs := [PTX.Opnd.reg 5525] } } :=
  codeSlice_at shardCode_ok (i := 371) rfl

theorem code_7028 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7028]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1499], srcs := [PTX.Opnd.reg 5526] } } :=
  codeSlice_at shardCode_ok (i := 372) rfl

theorem code_7029 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7029]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1500], srcs := [PTX.Opnd.reg 5527] } } :=
  codeSlice_at shardCode_ok (i := 373) rfl

theorem code_7030 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7030]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1501], srcs := [PTX.Opnd.reg 5528] } } :=
  codeSlice_at shardCode_ok (i := 374) rfl

theorem code_7031 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7031]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1502], srcs := [PTX.Opnd.reg 5529] } } :=
  codeSlice_at shardCode_ok (i := 375) rfl

theorem code_7032 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7032]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1503], srcs := [PTX.Opnd.reg 5530] } } :=
  codeSlice_at shardCode_ok (i := 376) rfl

theorem code_7033 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7033]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1504], srcs := [PTX.Opnd.reg 5531] } } :=
  codeSlice_at shardCode_ok (i := 377) rfl

theorem code_7034 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7034]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1505], srcs := [PTX.Opnd.reg 5532] } } :=
  codeSlice_at shardCode_ok (i := 378) rfl

theorem code_7035 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7035]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1506], srcs := [PTX.Opnd.reg 5533] } } :=
  codeSlice_at shardCode_ok (i := 379) rfl

theorem code_7036 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7036]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1507], srcs := [PTX.Opnd.reg 5534] } } :=
  codeSlice_at shardCode_ok (i := 380) rfl

theorem code_7037 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7037]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1508], srcs := [PTX.Opnd.reg 5535] } } :=
  codeSlice_at shardCode_ok (i := 381) rfl

theorem code_7038 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7038]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1509], srcs := [PTX.Opnd.reg 5536] } } :=
  codeSlice_at shardCode_ok (i := 382) rfl

theorem code_7039 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7039]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1510], srcs := [PTX.Opnd.reg 5537] } } :=
  codeSlice_at shardCode_ok (i := 383) rfl

theorem code_7040 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7040]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1511], srcs := [PTX.Opnd.reg 5538] } } :=
  codeSlice_at shardCode_ok (i := 384) rfl

theorem code_7041 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7041]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1512], srcs := [PTX.Opnd.reg 5539] } } :=
  codeSlice_at shardCode_ok (i := 385) rfl

theorem code_7042 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7042]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1513], srcs := [PTX.Opnd.reg 5540] } } :=
  codeSlice_at shardCode_ok (i := 386) rfl

theorem code_7043 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7043]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1514], srcs := [PTX.Opnd.reg 5541] } } :=
  codeSlice_at shardCode_ok (i := 387) rfl

theorem code_7044 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7044]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1515], srcs := [PTX.Opnd.reg 5542] } } :=
  codeSlice_at shardCode_ok (i := 388) rfl

theorem code_7045 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7045]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1516], srcs := [PTX.Opnd.reg 5543] } } :=
  codeSlice_at shardCode_ok (i := 389) rfl

theorem code_7046 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7046]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1517], srcs := [PTX.Opnd.reg 5544] } } :=
  codeSlice_at shardCode_ok (i := 390) rfl

theorem code_7047 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7047]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1518], srcs := [PTX.Opnd.reg 5545] } } :=
  codeSlice_at shardCode_ok (i := 391) rfl

theorem code_7048 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7048]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1519], srcs := [PTX.Opnd.reg 5546] } } :=
  codeSlice_at shardCode_ok (i := 392) rfl

theorem code_7049 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7049]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1520], srcs := [PTX.Opnd.reg 5547] } } :=
  codeSlice_at shardCode_ok (i := 393) rfl

theorem code_7050 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7050]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1521], srcs := [PTX.Opnd.reg 5548] } } :=
  codeSlice_at shardCode_ok (i := 394) rfl

theorem code_7051 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7051]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1522], srcs := [PTX.Opnd.reg 5549] } } :=
  codeSlice_at shardCode_ok (i := 395) rfl

theorem code_7052 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7052]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1523], srcs := [PTX.Opnd.reg 5550] } } :=
  codeSlice_at shardCode_ok (i := 396) rfl

theorem code_7053 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7053]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1524], srcs := [PTX.Opnd.reg 5551] } } :=
  codeSlice_at shardCode_ok (i := 397) rfl

theorem code_7054 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7054]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5648, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1496, PTX.Opnd.reg 1495] } } :=
  codeSlice_at shardCode_ok (i := 398) rfl

theorem code_7055 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7055]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5649, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1494, PTX.Opnd.reg 1493] } } :=
  codeSlice_at shardCode_ok (i := 399) rfl

theorem code_7056 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7056]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8757],
          srcs := [PTX.Opnd.reg 5649, PTX.Opnd.reg 5648] } } :=
  codeSlice_at shardCode_ok (i := 400) (by kernel_rfl)

theorem code_7057 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7057]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5650, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1500, PTX.Opnd.reg 1499] } } :=
  codeSlice_at shardCode_ok (i := 401) (by kernel_rfl)

theorem code_7058 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7058]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5651, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1498, PTX.Opnd.reg 1497] } } :=
  codeSlice_at shardCode_ok (i := 402) (by kernel_rfl)

theorem code_7059 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7059]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8758],
          srcs := [PTX.Opnd.reg 5651, PTX.Opnd.reg 5650] } } :=
  codeSlice_at shardCode_ok (i := 403) (by kernel_rfl)

theorem code_7060 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7060]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5652, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1504, PTX.Opnd.reg 1503] } } :=
  codeSlice_at shardCode_ok (i := 404) (by kernel_rfl)

theorem code_7061 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7061]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5653, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1502, PTX.Opnd.reg 1501] } } :=
  codeSlice_at shardCode_ok (i := 405) (by kernel_rfl)

theorem code_7062 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7062]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8759],
          srcs := [PTX.Opnd.reg 5653, PTX.Opnd.reg 5652] } } :=
  codeSlice_at shardCode_ok (i := 406) (by kernel_rfl)

theorem code_7063 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7063]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5654, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1508, PTX.Opnd.reg 1507] } } :=
  codeSlice_at shardCode_ok (i := 407) (by kernel_rfl)

theorem code_7064 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7064]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5655, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1506, PTX.Opnd.reg 1505] } } :=
  codeSlice_at shardCode_ok (i := 408) (by kernel_rfl)

theorem code_7065 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7065]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8760],
          srcs := [PTX.Opnd.reg 5655, PTX.Opnd.reg 5654] } } :=
  codeSlice_at shardCode_ok (i := 409) (by kernel_rfl)

theorem code_7066 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7066]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5656, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1512, PTX.Opnd.reg 1511] } } :=
  codeSlice_at shardCode_ok (i := 410) (by kernel_rfl)

theorem code_7067 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7067]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5657, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1510, PTX.Opnd.reg 1509] } } :=
  codeSlice_at shardCode_ok (i := 411) (by kernel_rfl)

theorem code_7068 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7068]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8761],
          srcs := [PTX.Opnd.reg 5657, PTX.Opnd.reg 5656] } } :=
  codeSlice_at shardCode_ok (i := 412) (by kernel_rfl)

theorem code_7069 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7069]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5658, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1516, PTX.Opnd.reg 1515] } } :=
  codeSlice_at shardCode_ok (i := 413) (by kernel_rfl)

theorem code_7070 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7070]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5659, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1514, PTX.Opnd.reg 1513] } } :=
  codeSlice_at shardCode_ok (i := 414) (by kernel_rfl)

theorem code_7071 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7071]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8762],
          srcs := [PTX.Opnd.reg 5659, PTX.Opnd.reg 5658] } } :=
  codeSlice_at shardCode_ok (i := 415) (by kernel_rfl)

theorem code_7072 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7072]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5660, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1520, PTX.Opnd.reg 1519] } } :=
  codeSlice_at shardCode_ok (i := 416) (by kernel_rfl)

theorem code_7073 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7073]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5661, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1518, PTX.Opnd.reg 1517] } } :=
  codeSlice_at shardCode_ok (i := 417) (by kernel_rfl)

theorem code_7074 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7074]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8763],
          srcs := [PTX.Opnd.reg 5661, PTX.Opnd.reg 5660] } } :=
  codeSlice_at shardCode_ok (i := 418) (by kernel_rfl)

theorem code_7075 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7075]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5662, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1524, PTX.Opnd.reg 1523] } } :=
  codeSlice_at shardCode_ok (i := 419) (by kernel_rfl)

theorem code_7076 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7076]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.bf16)) 2,
          src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
          sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
          pack := false, d := 5663, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1522, PTX.Opnd.reg 1521] } } :=
  codeSlice_at shardCode_ok (i := 420) (by kernel_rfl)

theorem code_7077 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7077]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8764],
          srcs := [PTX.Opnd.reg 5663, PTX.Opnd.reg 5662] } } :=
  codeSlice_at shardCode_ok (i := 421) (by kernel_rfl)

theorem code_7078 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7078]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1525], srcs := [PTX.Opnd.reg 5552] } } :=
  codeSlice_at shardCode_ok (i := 422) (by kernel_rfl)

theorem code_7079 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7079]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1526], srcs := [PTX.Opnd.reg 5553] } } :=
  codeSlice_at shardCode_ok (i := 423) (by kernel_rfl)

theorem code_7080 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7080]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1527], srcs := [PTX.Opnd.reg 5554] } } :=
  codeSlice_at shardCode_ok (i := 424) (by kernel_rfl)

theorem code_7081 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7081]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1528], srcs := [PTX.Opnd.reg 5555] } } :=
  codeSlice_at shardCode_ok (i := 425) (by kernel_rfl)

theorem code_7082 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7082]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1529], srcs := [PTX.Opnd.reg 5556] } } :=
  codeSlice_at shardCode_ok (i := 426) (by kernel_rfl)

theorem code_7083 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7083]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1530], srcs := [PTX.Opnd.reg 5557] } } :=
  codeSlice_at shardCode_ok (i := 427) (by kernel_rfl)

theorem code_7084 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7084]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1531], srcs := [PTX.Opnd.reg 5558] } } :=
  codeSlice_at shardCode_ok (i := 428) (by kernel_rfl)

theorem code_7085 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7085]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1532], srcs := [PTX.Opnd.reg 5559] } } :=
  codeSlice_at shardCode_ok (i := 429) (by kernel_rfl)

theorem code_7086 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7086]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1533], srcs := [PTX.Opnd.reg 5560] } } :=
  codeSlice_at shardCode_ok (i := 430) (by kernel_rfl)

theorem code_7087 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7087]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1534], srcs := [PTX.Opnd.reg 5561] } } :=
  codeSlice_at shardCode_ok (i := 431) (by kernel_rfl)

theorem code_7088 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7088]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1535], srcs := [PTX.Opnd.reg 5562] } } :=
  codeSlice_at shardCode_ok (i := 432) (by kernel_rfl)

theorem code_7089 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7089]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1536], srcs := [PTX.Opnd.reg 5563] } } :=
  codeSlice_at shardCode_ok (i := 433) (by kernel_rfl)

theorem code_7090 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7090]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5664], srcs := [PTX.Opnd.reg 5564, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 434) (by kernel_rfl)

theorem code_7091 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7091]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5665], srcs := [PTX.Opnd.reg 5565, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 435) (by kernel_rfl)

theorem code_7092 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7092]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8765],
          srcs := [PTX.Opnd.reg 5664, PTX.Opnd.reg 5665] } } :=
  codeSlice_at shardCode_ok (i := 436) (by kernel_rfl)

theorem code_7093 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7093]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5666],
          srcs := [PTX.Opnd.f32imm 1262485504] } } :=
  codeSlice_at shardCode_ok (i := 437) (by kernel_rfl)

theorem code_7094 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7094]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8766],
          srcs := [PTX.Opnd.reg 5666, PTX.Opnd.reg 5666] } } :=
  codeSlice_at shardCode_ok (i := 438) (by kernel_rfl)

theorem code_7095 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7095]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8767],
          srcs := [PTX.Opnd.reg 8765, PTX.Opnd.reg 8766] } } :=
  codeSlice_at shardCode_ok (i := 439) (by kernel_rfl)

theorem code_7096 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7096]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5129, some 5132], srcs := [PTX.Opnd.reg 8767] } } :=
  codeSlice_at shardCode_ok (i := 440) (by kernel_rfl)

theorem code_7097 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7097]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8768],
          srcs := [PTX.Opnd.reg 8767, PTX.Opnd.reg 8766] } } :=
  codeSlice_at shardCode_ok (i := 441) (by kernel_rfl)

theorem code_7098 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7098]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8769],
          srcs := [PTX.Opnd.reg 8765, PTX.Opnd.reg 8768] } } :=
  codeSlice_at shardCode_ok (i := 442) (by kernel_rfl)

theorem code_7099 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7099]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5667],
          srcs := [PTX.Opnd.f32imm 1047070372] } } :=
  codeSlice_at shardCode_ok (i := 443) (by kernel_rfl)

theorem code_7100 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7100]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8770],
          srcs := [PTX.Opnd.reg 5667, PTX.Opnd.reg 5667] } } :=
  codeSlice_at shardCode_ok (i := 444) (by kernel_rfl)

theorem code_7101 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7101]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5668],
          srcs := [PTX.Opnd.f32imm 1033760925] } } :=
  codeSlice_at shardCode_ok (i := 445) (by kernel_rfl)

theorem code_7102 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7102]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8771],
          srcs := [PTX.Opnd.reg 5668, PTX.Opnd.reg 5668] } } :=
  codeSlice_at shardCode_ok (i := 446) (by kernel_rfl)

theorem code_7103 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7103]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8772],
          srcs := [PTX.Opnd.reg 8771, PTX.Opnd.reg 8769, PTX.Opnd.reg 8770] } } :=
  codeSlice_at shardCode_ok (i := 447) (by kernel_rfl)

theorem code_7104 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7104]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5669],
          srcs := [PTX.Opnd.f32imm 1060238617] } } :=
  codeSlice_at shardCode_ok (i := 448) (by kernel_rfl)

theorem code_7105 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7105]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8773],
          srcs := [PTX.Opnd.reg 5669, PTX.Opnd.reg 5669] } } :=
  codeSlice_at shardCode_ok (i := 449) (by kernel_rfl)

theorem code_7106 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7106]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8774],
          srcs := [PTX.Opnd.reg 8772, PTX.Opnd.reg 8769, PTX.Opnd.reg 8773] } } :=
  codeSlice_at shardCode_ok (i := 450) (by kernel_rfl)

theorem code_7107 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7107]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5670],
          srcs := [PTX.Opnd.f32imm 1065353216] } } :=
  codeSlice_at shardCode_ok (i := 451) (by kernel_rfl)

theorem code_7108 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7108]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8775],
          srcs := [PTX.Opnd.reg 5670, PTX.Opnd.reg 5670] } } :=
  codeSlice_at shardCode_ok (i := 452) (by kernel_rfl)

theorem code_7109 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7109]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8776],
          srcs := [PTX.Opnd.reg 8774, PTX.Opnd.reg 8769, PTX.Opnd.reg 8775] } } :=
  codeSlice_at shardCode_ok (i := 453) (by kernel_rfl)

theorem code_7110 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7110]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5130, some 5133], srcs := [PTX.Opnd.reg 8776] } } :=
  codeSlice_at shardCode_ok (i := 454) (by kernel_rfl)

theorem code_7111 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7111]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9822],
          srcs := [PTX.Opnd.reg 5129] } } :=
  codeSlice_at shardCode_ok (i := 455) (by kernel_rfl)

theorem code_7112 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7112]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9823],
          srcs := [PTX.Opnd.reg 5130] } } :=
  codeSlice_at shardCode_ok (i := 456) (by kernel_rfl)

theorem code_7113 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7113]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9824], srcs := [PTX.Opnd.reg 9822, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 457) (by kernel_rfl)

theorem code_7114 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7114]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9825], srcs := [PTX.Opnd.reg 9824, PTX.Opnd.reg 9823] } } :=
  codeSlice_at shardCode_ok (i := 458) (by kernel_rfl)

theorem code_7115 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7115]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5128],
          srcs := [PTX.Opnd.reg 9825] } } :=
  codeSlice_at shardCode_ok (i := 459) (by kernel_rfl)

theorem code_7116 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7116]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9826],
          srcs := [PTX.Opnd.reg 5132] } } :=
  codeSlice_at shardCode_ok (i := 460) (by kernel_rfl)

theorem code_7117 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7117]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9827],
          srcs := [PTX.Opnd.reg 5133] } } :=
  codeSlice_at shardCode_ok (i := 461) (by kernel_rfl)

theorem code_7118 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7118]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9828], srcs := [PTX.Opnd.reg 9826, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 462) (by kernel_rfl)

theorem code_7119 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7119]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9829], srcs := [PTX.Opnd.reg 9828, PTX.Opnd.reg 9827] } } :=
  codeSlice_at shardCode_ok (i := 463) (by kernel_rfl)

theorem code_7120 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7120]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5131],
          srcs := [PTX.Opnd.reg 9829] } } :=
  codeSlice_at shardCode_ok (i := 464) (by kernel_rfl)

theorem code_7121 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7121]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5671], srcs := [PTX.Opnd.reg 5566, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 465) (by kernel_rfl)

theorem code_7122 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7122]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5672], srcs := [PTX.Opnd.reg 5567, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 466) (by kernel_rfl)

theorem code_7123 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7123]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8777],
          srcs := [PTX.Opnd.reg 5671, PTX.Opnd.reg 5672] } } :=
  codeSlice_at shardCode_ok (i := 467) (by kernel_rfl)

theorem code_7124 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7124]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8778],
          srcs := [PTX.Opnd.reg 8777, PTX.Opnd.reg 8766] } } :=
  codeSlice_at shardCode_ok (i := 468) (by kernel_rfl)

theorem code_7125 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7125]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5135, some 5138], srcs := [PTX.Opnd.reg 8778] } } :=
  codeSlice_at shardCode_ok (i := 469) (by kernel_rfl)

theorem code_7126 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7126]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8779],
          srcs := [PTX.Opnd.reg 8778, PTX.Opnd.reg 8766] } } :=
  codeSlice_at shardCode_ok (i := 470) (by kernel_rfl)

theorem code_7127 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7127]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8780],
          srcs := [PTX.Opnd.reg 8777, PTX.Opnd.reg 8779] } } :=
  codeSlice_at shardCode_ok (i := 471) (by kernel_rfl)

theorem code_7128 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7128]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8781],
          srcs := [PTX.Opnd.reg 8771, PTX.Opnd.reg 8780, PTX.Opnd.reg 8770] } } :=
  codeSlice_at shardCode_ok (i := 472) (by kernel_rfl)

theorem code_7129 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7129]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8782],
          srcs := [PTX.Opnd.reg 8781, PTX.Opnd.reg 8780, PTX.Opnd.reg 8773] } } :=
  codeSlice_at shardCode_ok (i := 473) (by kernel_rfl)

theorem code_7130 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7130]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8783],
          srcs := [PTX.Opnd.reg 8782, PTX.Opnd.reg 8780, PTX.Opnd.reg 8775] } } :=
  codeSlice_at shardCode_ok (i := 474) (by kernel_rfl)

theorem code_7131 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7131]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5136, some 5139], srcs := [PTX.Opnd.reg 8783] } } :=
  codeSlice_at shardCode_ok (i := 475) (by kernel_rfl)

theorem code_7132 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7132]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9830],
          srcs := [PTX.Opnd.reg 5135] } } :=
  codeSlice_at shardCode_ok (i := 476) (by kernel_rfl)

theorem code_7133 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7133]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9831],
          srcs := [PTX.Opnd.reg 5136] } } :=
  codeSlice_at shardCode_ok (i := 477) (by kernel_rfl)

theorem code_7134 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7134]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9832], srcs := [PTX.Opnd.reg 9830, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 478) (by kernel_rfl)

theorem code_7135 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7135]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9833], srcs := [PTX.Opnd.reg 9832, PTX.Opnd.reg 9831] } } :=
  codeSlice_at shardCode_ok (i := 479) (by kernel_rfl)

theorem code_7136 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7136]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5134],
          srcs := [PTX.Opnd.reg 9833] } } :=
  codeSlice_at shardCode_ok (i := 480) (by kernel_rfl)

theorem code_7137 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7137]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9834],
          srcs := [PTX.Opnd.reg 5138] } } :=
  codeSlice_at shardCode_ok (i := 481) (by kernel_rfl)

theorem code_7138 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7138]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9835],
          srcs := [PTX.Opnd.reg 5139] } } :=
  codeSlice_at shardCode_ok (i := 482) (by kernel_rfl)

theorem code_7139 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7139]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9836], srcs := [PTX.Opnd.reg 9834, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 483) (by kernel_rfl)

theorem code_7140 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7140]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9837], srcs := [PTX.Opnd.reg 9836, PTX.Opnd.reg 9835] } } :=
  codeSlice_at shardCode_ok (i := 484) (by kernel_rfl)

theorem code_7141 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7141]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 5137],
          srcs := [PTX.Opnd.reg 9837] } } :=
  codeSlice_at shardCode_ok (i := 485) (by kernel_rfl)

theorem code_7142 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7142]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1537], srcs := [PTX.Opnd.reg 5568] } } :=
  codeSlice_at shardCode_ok (i := 486) (by kernel_rfl)

theorem code_7143 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7143]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1538], srcs := [PTX.Opnd.reg 5569] } } :=
  codeSlice_at shardCode_ok (i := 487) (by kernel_rfl)

theorem code_7144 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7144]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1539], srcs := [PTX.Opnd.reg 5570] } } :=
  codeSlice_at shardCode_ok (i := 488) (by kernel_rfl)

theorem code_7145 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7145]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1540], srcs := [PTX.Opnd.reg 5571] } } :=
  codeSlice_at shardCode_ok (i := 489) (by kernel_rfl)

theorem code_7146 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7146]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1541], srcs := [PTX.Opnd.reg 5572] } } :=
  codeSlice_at shardCode_ok (i := 490) (by kernel_rfl)

theorem code_7147 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7147]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1542], srcs := [PTX.Opnd.reg 5573] } } :=
  codeSlice_at shardCode_ok (i := 491) (by kernel_rfl)

theorem code_7148 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7148]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1543], srcs := [PTX.Opnd.reg 5574] } } :=
  codeSlice_at shardCode_ok (i := 492) (by kernel_rfl)

theorem code_7149 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7149]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1544], srcs := [PTX.Opnd.reg 5575] } } :=
  codeSlice_at shardCode_ok (i := 493) (by kernel_rfl)

theorem code_7150 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7150]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1545], srcs := [PTX.Opnd.reg 5576] } } :=
  codeSlice_at shardCode_ok (i := 494) (by kernel_rfl)

theorem code_7151 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7151]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1546], srcs := [PTX.Opnd.reg 5577] } } :=
  codeSlice_at shardCode_ok (i := 495) (by kernel_rfl)

theorem code_7152 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7152]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1547], srcs := [PTX.Opnd.reg 5578] } } :=
  codeSlice_at shardCode_ok (i := 496) (by kernel_rfl)

theorem code_7153 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7153]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.ex2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 1548], srcs := [PTX.Opnd.reg 5579] } } :=
  codeSlice_at shardCode_ok (i := 497) (by kernel_rfl)

theorem code_7154 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7154]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5673], srcs := [PTX.Opnd.reg 5580, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 498) (by kernel_rfl)

theorem code_7155 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7155]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.max, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 5674], srcs := [PTX.Opnd.reg 5581, PTX.Opnd.f32imm 3271426048] } } :=
  codeSlice_at shardCode_ok (i := 499) (by kernel_rfl)

theorem code_7156 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7156]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 8784],
          srcs := [PTX.Opnd.reg 5673, PTX.Opnd.reg 5674] } } :=
  codeSlice_at shardCode_ok (i := 500) (by kernel_rfl)

theorem code_7157 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7157]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rm), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8785],
          srcs := [PTX.Opnd.reg 8784, PTX.Opnd.reg 8766] } } :=
  codeSlice_at shardCode_ok (i := 501) (by kernel_rfl)

theorem code_7158 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7158]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5141, some 5144], srcs := [PTX.Opnd.reg 8785] } } :=
  codeSlice_at shardCode_ok (i := 502) (by kernel_rfl)

theorem code_7159 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7159]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8786],
          srcs := [PTX.Opnd.reg 8785, PTX.Opnd.reg 8766] } } :=
  codeSlice_at shardCode_ok (i := 503) (by kernel_rfl)

theorem code_7160 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7160]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.sub, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8787],
          srcs := [PTX.Opnd.reg 8784, PTX.Opnd.reg 8786] } } :=
  codeSlice_at shardCode_ok (i := 504) (by kernel_rfl)

theorem code_7161 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7161]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8788],
          srcs := [PTX.Opnd.reg 8771, PTX.Opnd.reg 8787, PTX.Opnd.reg 8770] } } :=
  codeSlice_at shardCode_ok (i := 505) (by kernel_rfl)

theorem code_7162 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7162]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8789],
          srcs := [PTX.Opnd.reg 8788, PTX.Opnd.reg 8787, PTX.Opnd.reg 8773] } } :=
  codeSlice_at shardCode_ok (i := 506) (by kernel_rfl)

theorem code_7163 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7163]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 8790],
          srcs := [PTX.Opnd.reg 8789, PTX.Opnd.reg 8787, PTX.Opnd.reg 8775] } } :=
  codeSlice_at shardCode_ok (i := 507) (by kernel_rfl)

theorem code_7164 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7164]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 5142, some 5145], srcs := [PTX.Opnd.reg 8790] } } :=
  codeSlice_at shardCode_ok (i := 508) (by kernel_rfl)

theorem code_7165 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7165]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9838],
          srcs := [PTX.Opnd.reg 5141] } } :=
  codeSlice_at shardCode_ok (i := 509) (by kernel_rfl)

theorem code_7166 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7166]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9839],
          srcs := [PTX.Opnd.reg 5142] } } :=
  codeSlice_at shardCode_ok (i := 510) (by kernel_rfl)

theorem code_7167 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7167]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 9840], srcs := [PTX.Opnd.reg 9838, PTX.Opnd.imm 23] } } :=
  codeSlice_at shardCode_ok (i := 511) (by kernel_rfl)

end PTX.Kernels.TmlFa4Fwd.Flow

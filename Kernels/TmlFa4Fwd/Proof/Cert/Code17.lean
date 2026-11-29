-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Cert.Shard17

@[expose] public section

set_option linter.style.longLine false

namespace PTX.Kernels.TmlFa4Fwd.Flow
open PTX PTX.V5.Cert PTX.Kernels.TmlFa4Fwd.Proof.Shard17

theorem code_8704 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8704]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6739, some 6740], srcs := [PTX.Opnd.reg 9363] } } :=
  codeSlice_at shardCode_ok (i := 0) rfl

theorem code_8705 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8705]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6741, some 6742], srcs := [PTX.Opnd.reg 9362] } } :=
  codeSlice_at shardCode_ok (i := 1) rfl

theorem code_8706 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8706]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6528 32, off := 49152 }, dsts := [],
          srcs := [PTX.Opnd.reg 6741, PTX.Opnd.reg 6742, PTX.Opnd.reg 6739, PTX.Opnd.reg 6740],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 2) rfl

theorem code_8707 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8707]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6743], srcs := [PTX.Opnd.reg 1629, PTX.Opnd.imm 104] } } :=
  codeSlice_at shardCode_ok (i := 3) rfl

theorem code_8708 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8708]? = some
    { guard := none,
      op := PTX.Op.tcLd [6744, 6745, 6746, 6747, 6748, 6749, 6750, 6751] 6743 (PTX.TcShape.s32x32b)
        none } :=
  codeSlice_at shardCode_ok (i := 4) rfl

theorem code_8709 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8709]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9364],
          srcs := [PTX.Opnd.reg 6750, PTX.Opnd.reg 6751] } } :=
  codeSlice_at shardCode_ok (i := 5) rfl

theorem code_8710 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8710]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9365],
          srcs := [PTX.Opnd.reg 6748, PTX.Opnd.reg 6749] } } :=
  codeSlice_at shardCode_ok (i := 6) rfl

theorem code_8711 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8711]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9366],
          srcs := [PTX.Opnd.reg 6746, PTX.Opnd.reg 6747] } } :=
  codeSlice_at shardCode_ok (i := 7) rfl

theorem code_8712 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8712]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9367],
          srcs := [PTX.Opnd.reg 6744, PTX.Opnd.reg 6745] } } :=
  codeSlice_at shardCode_ok (i := 8) rfl

theorem code_8713 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8713]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 9) rfl

theorem code_8714 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8714]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9368],
          srcs := [PTX.Opnd.reg 9367, PTX.Opnd.reg 9259] } } :=
  codeSlice_at shardCode_ok (i := 10) rfl

theorem code_8715 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8715]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9369],
          srcs := [PTX.Opnd.reg 9366, PTX.Opnd.reg 9259] } } :=
  codeSlice_at shardCode_ok (i := 11) rfl

theorem code_8716 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8716]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9370],
          srcs := [PTX.Opnd.reg 9365, PTX.Opnd.reg 9259] } } :=
  codeSlice_at shardCode_ok (i := 12) rfl

theorem code_8717 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8717]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9371],
          srcs := [PTX.Opnd.reg 9364, PTX.Opnd.reg 9259] } } :=
  codeSlice_at shardCode_ok (i := 13) rfl

theorem code_8718 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8718]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6752, some 6753], srcs := [PTX.Opnd.reg 9369] } } :=
  codeSlice_at shardCode_ok (i := 14) rfl

theorem code_8719 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8719]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6754, some 6755], srcs := [PTX.Opnd.reg 9368] } } :=
  codeSlice_at shardCode_ok (i := 15) rfl

theorem code_8720 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8720]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6534 32, off := 49152 }, dsts := [],
          srcs := [PTX.Opnd.reg 6754, PTX.Opnd.reg 6755, PTX.Opnd.reg 6752, PTX.Opnd.reg 6753],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 16) rfl

theorem code_8721 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8721]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6756, some 6757], srcs := [PTX.Opnd.reg 9371] } } :=
  codeSlice_at shardCode_ok (i := 17) rfl

theorem code_8722 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8722]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6758, some 6759], srcs := [PTX.Opnd.reg 9370] } } :=
  codeSlice_at shardCode_ok (i := 18) rfl

theorem code_8723 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8723]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6547 32, off := 49152 }, dsts := [],
          srcs := [PTX.Opnd.reg 6758, PTX.Opnd.reg 6759, PTX.Opnd.reg 6756, PTX.Opnd.reg 6757],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 19) rfl

theorem code_8724 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8724]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6760], srcs := [PTX.Opnd.reg 1629, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 20) rfl

theorem code_8725 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8725]? = some
    { guard := none,
      op := PTX.Op.tcLd [6761, 6762, 6763, 6764, 6765, 6766, 6767, 6768] 6760 (PTX.TcShape.s32x32b)
        none } :=
  codeSlice_at shardCode_ok (i := 21) rfl

theorem code_8726 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8726]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9372],
          srcs := [PTX.Opnd.reg 6767, PTX.Opnd.reg 6768] } } :=
  codeSlice_at shardCode_ok (i := 22) rfl

theorem code_8727 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8727]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9373],
          srcs := [PTX.Opnd.reg 6765, PTX.Opnd.reg 6766] } } :=
  codeSlice_at shardCode_ok (i := 23) rfl

theorem code_8728 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8728]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9374],
          srcs := [PTX.Opnd.reg 6763, PTX.Opnd.reg 6764] } } :=
  codeSlice_at shardCode_ok (i := 24) rfl

theorem code_8729 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8729]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9375],
          srcs := [PTX.Opnd.reg 6761, PTX.Opnd.reg 6762] } } :=
  codeSlice_at shardCode_ok (i := 25) rfl

theorem code_8730 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8730]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 26) rfl

theorem code_8731 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8731]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9376],
          srcs := [PTX.Opnd.reg 9375, PTX.Opnd.reg 9259] } } :=
  codeSlice_at shardCode_ok (i := 27) rfl

theorem code_8732 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8732]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9377],
          srcs := [PTX.Opnd.reg 9374, PTX.Opnd.reg 9259] } } :=
  codeSlice_at shardCode_ok (i := 28) rfl

theorem code_8733 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8733]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9378],
          srcs := [PTX.Opnd.reg 9373, PTX.Opnd.reg 9259] } } :=
  codeSlice_at shardCode_ok (i := 29) rfl

theorem code_8734 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8734]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9379],
          srcs := [PTX.Opnd.reg 9372, PTX.Opnd.reg 9259] } } :=
  codeSlice_at shardCode_ok (i := 30) rfl

theorem code_8735 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8735]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6769, some 6770], srcs := [PTX.Opnd.reg 9377] } } :=
  codeSlice_at shardCode_ok (i := 31) rfl

theorem code_8736 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8736]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6771, some 6772], srcs := [PTX.Opnd.reg 9376] } } :=
  codeSlice_at shardCode_ok (i := 32) rfl

theorem code_8737 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8737]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6553 32, off := 49152 }, dsts := [],
          srcs := [PTX.Opnd.reg 6771, PTX.Opnd.reg 6772, PTX.Opnd.reg 6769, PTX.Opnd.reg 6770],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 33) rfl

theorem code_8738 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8738]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6773, some 6774], srcs := [PTX.Opnd.reg 9379] } } :=
  codeSlice_at shardCode_ok (i := 34) rfl

theorem code_8739 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8739]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6775, some 6776], srcs := [PTX.Opnd.reg 9378] } } :=
  codeSlice_at shardCode_ok (i := 35) rfl

theorem code_8740 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8740]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6566 32, off := 49152 }, dsts := [],
          srcs := [PTX.Opnd.reg 6775, PTX.Opnd.reg 6776, PTX.Opnd.reg 6773, PTX.Opnd.reg 6774],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 36) rfl

theorem code_8741 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8741]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6777], srcs := [PTX.Opnd.reg 1629, PTX.Opnd.imm 120] } } :=
  codeSlice_at shardCode_ok (i := 37) rfl

theorem code_8742 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8742]? = some
    { guard := none,
      op := PTX.Op.tcLd [6778, 6779, 6780, 6781, 6782, 6783, 6784, 6785] 6777 (PTX.TcShape.s32x32b)
        none } :=
  codeSlice_at shardCode_ok (i := 38) rfl

theorem code_8743 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8743]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9380],
          srcs := [PTX.Opnd.reg 6784, PTX.Opnd.reg 6785] } } :=
  codeSlice_at shardCode_ok (i := 39) rfl

theorem code_8744 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8744]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9381],
          srcs := [PTX.Opnd.reg 6782, PTX.Opnd.reg 6783] } } :=
  codeSlice_at shardCode_ok (i := 40) rfl

theorem code_8745 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8745]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9382],
          srcs := [PTX.Opnd.reg 6780, PTX.Opnd.reg 6781] } } :=
  codeSlice_at shardCode_ok (i := 41) rfl

theorem code_8746 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8746]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9383],
          srcs := [PTX.Opnd.reg 6778, PTX.Opnd.reg 6779] } } :=
  codeSlice_at shardCode_ok (i := 42) rfl

theorem code_8747 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8747]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 43) rfl

theorem code_8748 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8748]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9384],
          srcs := [PTX.Opnd.reg 9383, PTX.Opnd.reg 9259] } } :=
  codeSlice_at shardCode_ok (i := 44) rfl

theorem code_8749 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8749]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9385],
          srcs := [PTX.Opnd.reg 9382, PTX.Opnd.reg 9259] } } :=
  codeSlice_at shardCode_ok (i := 45) rfl

theorem code_8750 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8750]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9386],
          srcs := [PTX.Opnd.reg 9381, PTX.Opnd.reg 9259] } } :=
  codeSlice_at shardCode_ok (i := 46) rfl

theorem code_8751 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8751]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9387],
          srcs := [PTX.Opnd.reg 9380, PTX.Opnd.reg 9259] } } :=
  codeSlice_at shardCode_ok (i := 47) rfl

theorem code_8752 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8752]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6786, some 6787], srcs := [PTX.Opnd.reg 9385] } } :=
  codeSlice_at shardCode_ok (i := 48) rfl

theorem code_8753 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8753]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6788, some 6789], srcs := [PTX.Opnd.reg 9384] } } :=
  codeSlice_at shardCode_ok (i := 49) rfl

theorem code_8754 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8754]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6572 32, off := 49152 }, dsts := [],
          srcs := [PTX.Opnd.reg 6788, PTX.Opnd.reg 6789, PTX.Opnd.reg 6786, PTX.Opnd.reg 6787],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 50) rfl

theorem code_8755 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8755]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6790, some 6791], srcs := [PTX.Opnd.reg 9387] } } :=
  codeSlice_at shardCode_ok (i := 51) rfl

theorem code_8756 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8756]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6792, some 6793], srcs := [PTX.Opnd.reg 9386] } } :=
  codeSlice_at shardCode_ok (i := 52) rfl

theorem code_8757 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8757]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6585 32, off := 49152 }, dsts := [],
          srcs := [PTX.Opnd.reg 6792, PTX.Opnd.reg 6793, PTX.Opnd.reg 6790, PTX.Opnd.reg 6791],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 53) rfl

theorem code_8758 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8758]? = some
    { guard := none,
      op := PTX.Op.fence (PTX.FenceInstr.proxy
          (PTX.ProxyFence.async (some (PTX.StateSpace.shared (PTX.SharedWindow.cta)))) none
          none) } :=
  codeSlice_at shardCode_ok (i := 54) rfl

theorem code_8759 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8759]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 1614 0 (PTX.Opnd.imm 0) (PTX.Opnd.reg 6498) false true
        (PTX.MbarScope.cta) (some 9388) } :=
  codeSlice_at shardCode_ok (i := 55) rfl

theorem code_8760 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8760]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 2390 0 (PTX.Opnd.imm 0) (PTX.Opnd.reg 6498) false true
        (PTX.MbarScope.cta) (some 9389) } :=
  codeSlice_at shardCode_ok (i := 56) rfl

theorem code_8761 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8761]? = some
    { guard := none, op := PTX.Op.barSyncN (PTX.Opnd.reg 1626) (PTX.Opnd.imm 64) true } :=
  codeSlice_at shardCode_ok (i := 57) rfl

theorem code_8762 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8762]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 1627 32, off := 880 }, dsts := [some 1653], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 58) rfl

theorem code_8763 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8763]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 1627 32, off := 1904 }, dsts := [some 1654],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 59) rfl

theorem code_8764 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8764]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 1628 0 (PTX.Opnd.imm 0) (PTX.Opnd.reg 6498) false true
        (PTX.MbarScope.cta) (some 9390) } :=
  codeSlice_at shardCode_ok (i := 60) rfl

theorem code_8765 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8765]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.setp (PTX.FCmp.ord (PTX.Cmp.ne)) none,
          ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [], cmpTy := none, rnd := none,
          mode := PTX.FMode.ieee, ftz := false, sat := false, relu := false, oob := false,
          nanMod := false, xorsign := false, absMod := false, dsts := [some 740],
          srcs := [PTX.Opnd.reg 1653, PTX.Opnd.f32imm 0] } } :=
  codeSlice_at shardCode_ok (i := 61) rfl

theorem code_8766 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8766]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 6794],
          srcs := [PTX.Opnd.reg 1653, PTX.Opnd.f32imm 1065353216, PTX.Opnd.reg 740] } } :=
  codeSlice_at shardCode_ok (i := 62) rfl

theorem code_8767 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8767]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.rcp, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 6795], srcs := [PTX.Opnd.reg 6794] } } :=
  codeSlice_at shardCode_ok (i := 63) rfl

theorem code_8768 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8768]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6499], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 152] } } :=
  codeSlice_at shardCode_ok (i := 64) rfl

theorem code_8769 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8769]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9890 6499 0 (PTX.Opnd.reg 6496) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 65) rfl

theorem code_8770 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8770]? = some
    { guard := some (9890, false), op := PTX.Op.bra 8772 true } :=
  codeSlice_at shardCode_ok (i := 66) rfl

theorem code_8771 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8771]? = some
    { guard := none, op := PTX.Op.bra 8769 true } :=
  codeSlice_at shardCode_ok (i := 67) rfl

theorem code_8772 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8772]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9891 7131 0 (PTX.Opnd.reg 6498) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 68) rfl

theorem code_8773 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8773]? = some
    { guard := some (9891, false), op := PTX.Op.bra 8775 true } :=
  codeSlice_at shardCode_ok (i := 69) rfl

theorem code_8774 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8774]? = some
    { guard := none, op := PTX.Op.bra 8772 true } :=
  codeSlice_at shardCode_ok (i := 70) rfl

theorem code_8775 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8775]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9391],
          srcs := [PTX.Opnd.reg 6795, PTX.Opnd.reg 6795] } } :=
  codeSlice_at shardCode_ok (i := 71) rfl

theorem code_8776 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8776]? = some
    { guard := none,
      op := PTX.Op.tcLd [6796, 6797, 6798, 6799, 6800, 6801, 6802, 6803] 1633 (PTX.TcShape.s32x32b)
        none } :=
  codeSlice_at shardCode_ok (i := 72) rfl

theorem code_8777 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8777]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9392],
          srcs := [PTX.Opnd.reg 6802, PTX.Opnd.reg 6803] } } :=
  codeSlice_at shardCode_ok (i := 73) rfl

theorem code_8778 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8778]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9393],
          srcs := [PTX.Opnd.reg 6800, PTX.Opnd.reg 6801] } } :=
  codeSlice_at shardCode_ok (i := 74) rfl

theorem code_8779 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8779]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9394],
          srcs := [PTX.Opnd.reg 6798, PTX.Opnd.reg 6799] } } :=
  codeSlice_at shardCode_ok (i := 75) rfl

theorem code_8780 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8780]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9395],
          srcs := [PTX.Opnd.reg 6796, PTX.Opnd.reg 6797] } } :=
  codeSlice_at shardCode_ok (i := 76) rfl

theorem code_8781 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8781]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 77) rfl

theorem code_8782 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8782]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9396],
          srcs := [PTX.Opnd.reg 9395, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 78) rfl

theorem code_8783 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8783]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9397],
          srcs := [PTX.Opnd.reg 9394, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 79) rfl

theorem code_8784 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8784]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9398],
          srcs := [PTX.Opnd.reg 9393, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 80) rfl

theorem code_8785 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8785]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9399],
          srcs := [PTX.Opnd.reg 9392, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 81) rfl

theorem code_8786 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8786]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6804, some 6805], srcs := [PTX.Opnd.reg 9397] } } :=
  codeSlice_at shardCode_ok (i := 82) rfl

theorem code_8787 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8787]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6806, some 6807], srcs := [PTX.Opnd.reg 9396] } } :=
  codeSlice_at shardCode_ok (i := 83) rfl

theorem code_8788 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8788]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6508 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 6806, PTX.Opnd.reg 6807, PTX.Opnd.reg 6804, PTX.Opnd.reg 6805],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 84) rfl

theorem code_8789 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8789]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6808], srcs := [PTX.Opnd.reg 6508, PTX.Opnd.reg 6500] } } :=
  codeSlice_at shardCode_ok (i := 85) rfl

theorem code_8790 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8790]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6809, some 6810], srcs := [PTX.Opnd.reg 9399] } } :=
  codeSlice_at shardCode_ok (i := 86) rfl

theorem code_8791 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8791]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6811, some 6812], srcs := [PTX.Opnd.reg 9398] } } :=
  codeSlice_at shardCode_ok (i := 87) rfl

theorem code_8792 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8792]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6808 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 6811, PTX.Opnd.reg 6812, PTX.Opnd.reg 6809, PTX.Opnd.reg 6810],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 88) rfl

theorem code_8793 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8793]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6813], srcs := [PTX.Opnd.reg 1629, PTX.Opnd.imm 136] } } :=
  codeSlice_at shardCode_ok (i := 89) rfl

theorem code_8794 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8794]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6814], srcs := [PTX.Opnd.reg 6508, PTX.Opnd.reg 6502] } } :=
  codeSlice_at shardCode_ok (i := 90) rfl

theorem code_8795 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8795]? = some
    { guard := none,
      op := PTX.Op.tcLd [6815, 6816, 6817, 6818, 6819, 6820, 6821, 6822] 6813 (PTX.TcShape.s32x32b)
        none } :=
  codeSlice_at shardCode_ok (i := 91) rfl

theorem code_8796 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8796]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9400],
          srcs := [PTX.Opnd.reg 6821, PTX.Opnd.reg 6822] } } :=
  codeSlice_at shardCode_ok (i := 92) rfl

theorem code_8797 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8797]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9401],
          srcs := [PTX.Opnd.reg 6819, PTX.Opnd.reg 6820] } } :=
  codeSlice_at shardCode_ok (i := 93) rfl

theorem code_8798 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8798]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9402],
          srcs := [PTX.Opnd.reg 6817, PTX.Opnd.reg 6818] } } :=
  codeSlice_at shardCode_ok (i := 94) rfl

theorem code_8799 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8799]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9403],
          srcs := [PTX.Opnd.reg 6815, PTX.Opnd.reg 6816] } } :=
  codeSlice_at shardCode_ok (i := 95) rfl

theorem code_8800 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8800]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 96) rfl

theorem code_8801 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8801]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9404],
          srcs := [PTX.Opnd.reg 9403, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 97) rfl

theorem code_8802 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8802]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9405],
          srcs := [PTX.Opnd.reg 9402, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 98) rfl

theorem code_8803 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8803]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9406],
          srcs := [PTX.Opnd.reg 9401, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 99) rfl

theorem code_8804 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8804]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9407],
          srcs := [PTX.Opnd.reg 9400, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 100) rfl

theorem code_8805 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8805]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6823, some 6824], srcs := [PTX.Opnd.reg 9405] } } :=
  codeSlice_at shardCode_ok (i := 101) rfl

theorem code_8806 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8806]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6825, some 6826], srcs := [PTX.Opnd.reg 9404] } } :=
  codeSlice_at shardCode_ok (i := 102) rfl

theorem code_8807 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8807]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6814 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 6825, PTX.Opnd.reg 6826, PTX.Opnd.reg 6823, PTX.Opnd.reg 6824],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 103) rfl

theorem code_8808 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8808]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6827], srcs := [PTX.Opnd.reg 6814, PTX.Opnd.reg 6500] } } :=
  codeSlice_at shardCode_ok (i := 104) rfl

theorem code_8809 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8809]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6828, some 6829], srcs := [PTX.Opnd.reg 9407] } } :=
  codeSlice_at shardCode_ok (i := 105) rfl

theorem code_8810 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8810]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6830, some 6831], srcs := [PTX.Opnd.reg 9406] } } :=
  codeSlice_at shardCode_ok (i := 106) rfl

theorem code_8811 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8811]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6827 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 6830, PTX.Opnd.reg 6831, PTX.Opnd.reg 6828, PTX.Opnd.reg 6829],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 107) rfl

theorem code_8812 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8812]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6832], srcs := [PTX.Opnd.reg 1629, PTX.Opnd.imm 144] } } :=
  codeSlice_at shardCode_ok (i := 108) rfl

theorem code_8813 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8813]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6833], srcs := [PTX.Opnd.reg 6508, PTX.Opnd.reg 6504] } } :=
  codeSlice_at shardCode_ok (i := 109) rfl

theorem code_8814 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8814]? = some
    { guard := none,
      op := PTX.Op.tcLd [6834, 6835, 6836, 6837, 6838, 6839, 6840, 6841] 6832 (PTX.TcShape.s32x32b)
        none } :=
  codeSlice_at shardCode_ok (i := 110) rfl

theorem code_8815 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8815]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9408],
          srcs := [PTX.Opnd.reg 6840, PTX.Opnd.reg 6841] } } :=
  codeSlice_at shardCode_ok (i := 111) rfl

theorem code_8816 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8816]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9409],
          srcs := [PTX.Opnd.reg 6838, PTX.Opnd.reg 6839] } } :=
  codeSlice_at shardCode_ok (i := 112) rfl

theorem code_8817 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8817]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9410],
          srcs := [PTX.Opnd.reg 6836, PTX.Opnd.reg 6837] } } :=
  codeSlice_at shardCode_ok (i := 113) rfl

theorem code_8818 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8818]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9411],
          srcs := [PTX.Opnd.reg 6834, PTX.Opnd.reg 6835] } } :=
  codeSlice_at shardCode_ok (i := 114) rfl

theorem code_8819 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8819]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 115) rfl

theorem code_8820 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8820]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9412],
          srcs := [PTX.Opnd.reg 9411, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 116) rfl

theorem code_8821 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8821]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9413],
          srcs := [PTX.Opnd.reg 9410, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 117) rfl

theorem code_8822 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8822]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9414],
          srcs := [PTX.Opnd.reg 9409, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 118) rfl

theorem code_8823 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8823]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9415],
          srcs := [PTX.Opnd.reg 9408, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 119) rfl

theorem code_8824 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8824]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6842, some 6843], srcs := [PTX.Opnd.reg 9413] } } :=
  codeSlice_at shardCode_ok (i := 120) rfl

theorem code_8825 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8825]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6844, some 6845], srcs := [PTX.Opnd.reg 9412] } } :=
  codeSlice_at shardCode_ok (i := 121) rfl

theorem code_8826 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8826]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6833 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 6844, PTX.Opnd.reg 6845, PTX.Opnd.reg 6842, PTX.Opnd.reg 6843],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 122) rfl

theorem code_8827 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8827]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6846], srcs := [PTX.Opnd.reg 6833, PTX.Opnd.reg 6500] } } :=
  codeSlice_at shardCode_ok (i := 123) rfl

theorem code_8828 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8828]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6847, some 6848], srcs := [PTX.Opnd.reg 9415] } } :=
  codeSlice_at shardCode_ok (i := 124) rfl

theorem code_8829 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8829]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6849, some 6850], srcs := [PTX.Opnd.reg 9414] } } :=
  codeSlice_at shardCode_ok (i := 125) rfl

theorem code_8830 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8830]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6846 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 6849, PTX.Opnd.reg 6850, PTX.Opnd.reg 6847, PTX.Opnd.reg 6848],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 126) rfl

theorem code_8831 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8831]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6851], srcs := [PTX.Opnd.reg 1629, PTX.Opnd.imm 152] } } :=
  codeSlice_at shardCode_ok (i := 127) rfl

theorem code_8832 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8832]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6852], srcs := [PTX.Opnd.reg 6833, PTX.Opnd.reg 6502] } } :=
  codeSlice_at shardCode_ok (i := 128) rfl

theorem code_8833 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8833]? = some
    { guard := none,
      op := PTX.Op.tcLd [6853, 6854, 6855, 6856, 6857, 6858, 6859, 6860] 6851 (PTX.TcShape.s32x32b)
        none } :=
  codeSlice_at shardCode_ok (i := 129) rfl

theorem code_8834 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8834]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9416],
          srcs := [PTX.Opnd.reg 6859, PTX.Opnd.reg 6860] } } :=
  codeSlice_at shardCode_ok (i := 130) rfl

theorem code_8835 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8835]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9417],
          srcs := [PTX.Opnd.reg 6857, PTX.Opnd.reg 6858] } } :=
  codeSlice_at shardCode_ok (i := 131) rfl

theorem code_8836 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8836]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9418],
          srcs := [PTX.Opnd.reg 6855, PTX.Opnd.reg 6856] } } :=
  codeSlice_at shardCode_ok (i := 132) rfl

theorem code_8837 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8837]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9419],
          srcs := [PTX.Opnd.reg 6853, PTX.Opnd.reg 6854] } } :=
  codeSlice_at shardCode_ok (i := 133) rfl

theorem code_8838 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8838]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 134) rfl

theorem code_8839 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8839]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9420],
          srcs := [PTX.Opnd.reg 9419, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 135) rfl

theorem code_8840 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8840]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9421],
          srcs := [PTX.Opnd.reg 9418, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 136) rfl

theorem code_8841 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8841]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9422],
          srcs := [PTX.Opnd.reg 9417, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 137) rfl

theorem code_8842 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8842]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9423],
          srcs := [PTX.Opnd.reg 9416, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 138) rfl

theorem code_8843 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8843]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6861, some 6862], srcs := [PTX.Opnd.reg 9421] } } :=
  codeSlice_at shardCode_ok (i := 139) rfl

theorem code_8844 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8844]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6863, some 6864], srcs := [PTX.Opnd.reg 9420] } } :=
  codeSlice_at shardCode_ok (i := 140) rfl

theorem code_8845 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8845]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6852 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 6863, PTX.Opnd.reg 6864, PTX.Opnd.reg 6861, PTX.Opnd.reg 6862],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 141) rfl

theorem code_8846 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8846]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6865], srcs := [PTX.Opnd.reg 6852, PTX.Opnd.reg 6500] } } :=
  codeSlice_at shardCode_ok (i := 142) rfl

theorem code_8847 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8847]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6866, some 6867], srcs := [PTX.Opnd.reg 9423] } } :=
  codeSlice_at shardCode_ok (i := 143) rfl

theorem code_8848 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8848]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6868, some 6869], srcs := [PTX.Opnd.reg 9422] } } :=
  codeSlice_at shardCode_ok (i := 144) rfl

theorem code_8849 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8849]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6865 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 6868, PTX.Opnd.reg 6869, PTX.Opnd.reg 6866, PTX.Opnd.reg 6867],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 145) rfl

theorem code_8850 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8850]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6870], srcs := [PTX.Opnd.reg 1629, PTX.Opnd.imm 160] } } :=
  codeSlice_at shardCode_ok (i := 146) rfl

theorem code_8851 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8851]? = some
    { guard := none,
      op := PTX.Op.tcLd [6871, 6872, 6873, 6874, 6875, 6876, 6877, 6878] 6870 (PTX.TcShape.s32x32b)
        none } :=
  codeSlice_at shardCode_ok (i := 147) rfl

theorem code_8852 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8852]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9424],
          srcs := [PTX.Opnd.reg 6877, PTX.Opnd.reg 6878] } } :=
  codeSlice_at shardCode_ok (i := 148) rfl

theorem code_8853 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8853]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9425],
          srcs := [PTX.Opnd.reg 6875, PTX.Opnd.reg 6876] } } :=
  codeSlice_at shardCode_ok (i := 149) rfl

theorem code_8854 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8854]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9426],
          srcs := [PTX.Opnd.reg 6873, PTX.Opnd.reg 6874] } } :=
  codeSlice_at shardCode_ok (i := 150) rfl

theorem code_8855 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8855]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9427],
          srcs := [PTX.Opnd.reg 6871, PTX.Opnd.reg 6872] } } :=
  codeSlice_at shardCode_ok (i := 151) rfl

theorem code_8856 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8856]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 152) rfl

theorem code_8857 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8857]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9428],
          srcs := [PTX.Opnd.reg 9427, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 153) rfl

theorem code_8858 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8858]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9429],
          srcs := [PTX.Opnd.reg 9426, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 154) rfl

theorem code_8859 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8859]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9430],
          srcs := [PTX.Opnd.reg 9425, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 155) rfl

theorem code_8860 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8860]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9431],
          srcs := [PTX.Opnd.reg 9424, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 156) rfl

theorem code_8861 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8861]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6879, some 6880], srcs := [PTX.Opnd.reg 9429] } } :=
  codeSlice_at shardCode_ok (i := 157) rfl

theorem code_8862 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8862]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6881, some 6882], srcs := [PTX.Opnd.reg 9428] } } :=
  codeSlice_at shardCode_ok (i := 158) rfl

theorem code_8863 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8863]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6508 32, off := 16384 }, dsts := [],
          srcs := [PTX.Opnd.reg 6881, PTX.Opnd.reg 6882, PTX.Opnd.reg 6879, PTX.Opnd.reg 6880],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 159) rfl

theorem code_8864 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8864]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6883, some 6884], srcs := [PTX.Opnd.reg 9431] } } :=
  codeSlice_at shardCode_ok (i := 160) rfl

theorem code_8865 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8865]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6885, some 6886], srcs := [PTX.Opnd.reg 9430] } } :=
  codeSlice_at shardCode_ok (i := 161) rfl

theorem code_8866 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8866]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6808 32, off := 16384 }, dsts := [],
          srcs := [PTX.Opnd.reg 6885, PTX.Opnd.reg 6886, PTX.Opnd.reg 6883, PTX.Opnd.reg 6884],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 162) rfl

theorem code_8867 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8867]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6887], srcs := [PTX.Opnd.reg 1629, PTX.Opnd.imm 168] } } :=
  codeSlice_at shardCode_ok (i := 163) rfl

theorem code_8868 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8868]? = some
    { guard := none,
      op := PTX.Op.tcLd [6888, 6889, 6890, 6891, 6892, 6893, 6894, 6895] 6887 (PTX.TcShape.s32x32b)
        none } :=
  codeSlice_at shardCode_ok (i := 164) rfl

theorem code_8869 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8869]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9432],
          srcs := [PTX.Opnd.reg 6894, PTX.Opnd.reg 6895] } } :=
  codeSlice_at shardCode_ok (i := 165) rfl

theorem code_8870 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8870]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9433],
          srcs := [PTX.Opnd.reg 6892, PTX.Opnd.reg 6893] } } :=
  codeSlice_at shardCode_ok (i := 166) rfl

theorem code_8871 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8871]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9434],
          srcs := [PTX.Opnd.reg 6890, PTX.Opnd.reg 6891] } } :=
  codeSlice_at shardCode_ok (i := 167) rfl

theorem code_8872 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8872]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9435],
          srcs := [PTX.Opnd.reg 6888, PTX.Opnd.reg 6889] } } :=
  codeSlice_at shardCode_ok (i := 168) rfl

theorem code_8873 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8873]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 169) rfl

theorem code_8874 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8874]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9436],
          srcs := [PTX.Opnd.reg 9435, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 170) rfl

theorem code_8875 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8875]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9437],
          srcs := [PTX.Opnd.reg 9434, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 171) rfl

theorem code_8876 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8876]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9438],
          srcs := [PTX.Opnd.reg 9433, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 172) rfl

theorem code_8877 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8877]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9439],
          srcs := [PTX.Opnd.reg 9432, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 173) rfl

theorem code_8878 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8878]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6896, some 6897], srcs := [PTX.Opnd.reg 9437] } } :=
  codeSlice_at shardCode_ok (i := 174) rfl

theorem code_8879 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8879]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6898, some 6899], srcs := [PTX.Opnd.reg 9436] } } :=
  codeSlice_at shardCode_ok (i := 175) rfl

theorem code_8880 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8880]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6814 32, off := 16384 }, dsts := [],
          srcs := [PTX.Opnd.reg 6898, PTX.Opnd.reg 6899, PTX.Opnd.reg 6896, PTX.Opnd.reg 6897],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 176) rfl

theorem code_8881 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8881]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6900, some 6901], srcs := [PTX.Opnd.reg 9439] } } :=
  codeSlice_at shardCode_ok (i := 177) rfl

theorem code_8882 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8882]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6902, some 6903], srcs := [PTX.Opnd.reg 9438] } } :=
  codeSlice_at shardCode_ok (i := 178) rfl

theorem code_8883 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8883]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6827 32, off := 16384 }, dsts := [],
          srcs := [PTX.Opnd.reg 6902, PTX.Opnd.reg 6903, PTX.Opnd.reg 6900, PTX.Opnd.reg 6901],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 179) rfl

theorem code_8884 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8884]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6904], srcs := [PTX.Opnd.reg 1629, PTX.Opnd.imm 176] } } :=
  codeSlice_at shardCode_ok (i := 180) rfl

theorem code_8885 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8885]? = some
    { guard := none,
      op := PTX.Op.tcLd [6905, 6906, 6907, 6908, 6909, 6910, 6911, 6912] 6904 (PTX.TcShape.s32x32b)
        none } :=
  codeSlice_at shardCode_ok (i := 181) rfl

theorem code_8886 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8886]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9440],
          srcs := [PTX.Opnd.reg 6911, PTX.Opnd.reg 6912] } } :=
  codeSlice_at shardCode_ok (i := 182) rfl

theorem code_8887 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8887]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9441],
          srcs := [PTX.Opnd.reg 6909, PTX.Opnd.reg 6910] } } :=
  codeSlice_at shardCode_ok (i := 183) rfl

theorem code_8888 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8888]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9442],
          srcs := [PTX.Opnd.reg 6907, PTX.Opnd.reg 6908] } } :=
  codeSlice_at shardCode_ok (i := 184) rfl

theorem code_8889 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8889]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9443],
          srcs := [PTX.Opnd.reg 6905, PTX.Opnd.reg 6906] } } :=
  codeSlice_at shardCode_ok (i := 185) rfl

theorem code_8890 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8890]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 186) rfl

theorem code_8891 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8891]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9444],
          srcs := [PTX.Opnd.reg 9443, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 187) rfl

theorem code_8892 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8892]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9445],
          srcs := [PTX.Opnd.reg 9442, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 188) rfl

theorem code_8893 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8893]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9446],
          srcs := [PTX.Opnd.reg 9441, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 189) rfl

theorem code_8894 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8894]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9447],
          srcs := [PTX.Opnd.reg 9440, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 190) rfl

theorem code_8895 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8895]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6913, some 6914], srcs := [PTX.Opnd.reg 9445] } } :=
  codeSlice_at shardCode_ok (i := 191) rfl

theorem code_8896 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8896]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6915, some 6916], srcs := [PTX.Opnd.reg 9444] } } :=
  codeSlice_at shardCode_ok (i := 192) rfl

theorem code_8897 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8897]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6833 32, off := 16384 }, dsts := [],
          srcs := [PTX.Opnd.reg 6915, PTX.Opnd.reg 6916, PTX.Opnd.reg 6913, PTX.Opnd.reg 6914],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 193) rfl

theorem code_8898 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8898]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6917, some 6918], srcs := [PTX.Opnd.reg 9447] } } :=
  codeSlice_at shardCode_ok (i := 194) rfl

theorem code_8899 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8899]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6919, some 6920], srcs := [PTX.Opnd.reg 9446] } } :=
  codeSlice_at shardCode_ok (i := 195) rfl

theorem code_8900 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8900]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6846 32, off := 16384 }, dsts := [],
          srcs := [PTX.Opnd.reg 6919, PTX.Opnd.reg 6920, PTX.Opnd.reg 6917, PTX.Opnd.reg 6918],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 196) rfl

theorem code_8901 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8901]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6921], srcs := [PTX.Opnd.reg 1629, PTX.Opnd.imm 184] } } :=
  codeSlice_at shardCode_ok (i := 197) rfl

theorem code_8902 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8902]? = some
    { guard := none,
      op := PTX.Op.tcLd [6922, 6923, 6924, 6925, 6926, 6927, 6928, 6929] 6921 (PTX.TcShape.s32x32b)
        none } :=
  codeSlice_at shardCode_ok (i := 198) rfl

theorem code_8903 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8903]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9448],
          srcs := [PTX.Opnd.reg 6928, PTX.Opnd.reg 6929] } } :=
  codeSlice_at shardCode_ok (i := 199) rfl

theorem code_8904 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8904]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9449],
          srcs := [PTX.Opnd.reg 6926, PTX.Opnd.reg 6927] } } :=
  codeSlice_at shardCode_ok (i := 200) rfl

theorem code_8905 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8905]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9450],
          srcs := [PTX.Opnd.reg 6924, PTX.Opnd.reg 6925] } } :=
  codeSlice_at shardCode_ok (i := 201) rfl

theorem code_8906 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8906]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9451],
          srcs := [PTX.Opnd.reg 6922, PTX.Opnd.reg 6923] } } :=
  codeSlice_at shardCode_ok (i := 202) rfl

theorem code_8907 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8907]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 203) rfl

theorem code_8908 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8908]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9452],
          srcs := [PTX.Opnd.reg 9451, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 204) rfl

theorem code_8909 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8909]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9453],
          srcs := [PTX.Opnd.reg 9450, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 205) rfl

theorem code_8910 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8910]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9454],
          srcs := [PTX.Opnd.reg 9449, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 206) rfl

theorem code_8911 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8911]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9455],
          srcs := [PTX.Opnd.reg 9448, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 207) rfl

theorem code_8912 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8912]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6930, some 6931], srcs := [PTX.Opnd.reg 9453] } } :=
  codeSlice_at shardCode_ok (i := 208) rfl

theorem code_8913 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8913]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6932, some 6933], srcs := [PTX.Opnd.reg 9452] } } :=
  codeSlice_at shardCode_ok (i := 209) rfl

theorem code_8914 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8914]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6852 32, off := 16384 }, dsts := [],
          srcs := [PTX.Opnd.reg 6932, PTX.Opnd.reg 6933, PTX.Opnd.reg 6930, PTX.Opnd.reg 6931],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 210) rfl

theorem code_8915 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8915]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6934, some 6935], srcs := [PTX.Opnd.reg 9455] } } :=
  codeSlice_at shardCode_ok (i := 211) rfl

theorem code_8916 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8916]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6936, some 6937], srcs := [PTX.Opnd.reg 9454] } } :=
  codeSlice_at shardCode_ok (i := 212) rfl

theorem code_8917 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8917]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6865 32, off := 16384 }, dsts := [],
          srcs := [PTX.Opnd.reg 6936, PTX.Opnd.reg 6937, PTX.Opnd.reg 6934, PTX.Opnd.reg 6935],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 213) rfl

theorem code_8918 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8918]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6938], srcs := [PTX.Opnd.reg 1629, PTX.Opnd.imm 192] } } :=
  codeSlice_at shardCode_ok (i := 214) rfl

theorem code_8919 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8919]? = some
    { guard := none,
      op := PTX.Op.tcLd [6939, 6940, 6941, 6942, 6943, 6944, 6945, 6946] 6938 (PTX.TcShape.s32x32b)
        none } :=
  codeSlice_at shardCode_ok (i := 215) rfl

theorem code_8920 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8920]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9456],
          srcs := [PTX.Opnd.reg 6945, PTX.Opnd.reg 6946] } } :=
  codeSlice_at shardCode_ok (i := 216) rfl

theorem code_8921 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8921]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9457],
          srcs := [PTX.Opnd.reg 6943, PTX.Opnd.reg 6944] } } :=
  codeSlice_at shardCode_ok (i := 217) rfl

theorem code_8922 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8922]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9458],
          srcs := [PTX.Opnd.reg 6941, PTX.Opnd.reg 6942] } } :=
  codeSlice_at shardCode_ok (i := 218) rfl

theorem code_8923 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8923]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9459],
          srcs := [PTX.Opnd.reg 6939, PTX.Opnd.reg 6940] } } :=
  codeSlice_at shardCode_ok (i := 219) rfl

theorem code_8924 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8924]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 220) rfl

theorem code_8925 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8925]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9460],
          srcs := [PTX.Opnd.reg 9459, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 221) rfl

theorem code_8926 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8926]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9461],
          srcs := [PTX.Opnd.reg 9458, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 222) rfl

theorem code_8927 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8927]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9462],
          srcs := [PTX.Opnd.reg 9457, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 223) rfl

theorem code_8928 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8928]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9463],
          srcs := [PTX.Opnd.reg 9456, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 224) rfl

theorem code_8929 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8929]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6947, some 6948], srcs := [PTX.Opnd.reg 9461] } } :=
  codeSlice_at shardCode_ok (i := 225) rfl

theorem code_8930 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8930]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6949, some 6950], srcs := [PTX.Opnd.reg 9460] } } :=
  codeSlice_at shardCode_ok (i := 226) rfl

theorem code_8931 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8931]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6508 32, off := 32768 }, dsts := [],
          srcs := [PTX.Opnd.reg 6949, PTX.Opnd.reg 6950, PTX.Opnd.reg 6947, PTX.Opnd.reg 6948],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 227) rfl

theorem code_8932 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8932]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6951, some 6952], srcs := [PTX.Opnd.reg 9463] } } :=
  codeSlice_at shardCode_ok (i := 228) rfl

theorem code_8933 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8933]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6953, some 6954], srcs := [PTX.Opnd.reg 9462] } } :=
  codeSlice_at shardCode_ok (i := 229) rfl

theorem code_8934 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8934]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6808 32, off := 32768 }, dsts := [],
          srcs := [PTX.Opnd.reg 6953, PTX.Opnd.reg 6954, PTX.Opnd.reg 6951, PTX.Opnd.reg 6952],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 230) rfl

theorem code_8935 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8935]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6955], srcs := [PTX.Opnd.reg 1629, PTX.Opnd.imm 200] } } :=
  codeSlice_at shardCode_ok (i := 231) rfl

theorem code_8936 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8936]? = some
    { guard := none,
      op := PTX.Op.tcLd [6956, 6957, 6958, 6959, 6960, 6961, 6962, 6963] 6955 (PTX.TcShape.s32x32b)
        none } :=
  codeSlice_at shardCode_ok (i := 232) rfl

theorem code_8937 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8937]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9464],
          srcs := [PTX.Opnd.reg 6962, PTX.Opnd.reg 6963] } } :=
  codeSlice_at shardCode_ok (i := 233) rfl

theorem code_8938 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8938]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9465],
          srcs := [PTX.Opnd.reg 6960, PTX.Opnd.reg 6961] } } :=
  codeSlice_at shardCode_ok (i := 234) rfl

theorem code_8939 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8939]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9466],
          srcs := [PTX.Opnd.reg 6958, PTX.Opnd.reg 6959] } } :=
  codeSlice_at shardCode_ok (i := 235) rfl

theorem code_8940 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8940]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9467],
          srcs := [PTX.Opnd.reg 6956, PTX.Opnd.reg 6957] } } :=
  codeSlice_at shardCode_ok (i := 236) rfl

theorem code_8941 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8941]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 237) rfl

theorem code_8942 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8942]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9468],
          srcs := [PTX.Opnd.reg 9467, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 238) rfl

theorem code_8943 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8943]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9469],
          srcs := [PTX.Opnd.reg 9466, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 239) rfl

theorem code_8944 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8944]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9470],
          srcs := [PTX.Opnd.reg 9465, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 240) rfl

theorem code_8945 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8945]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9471],
          srcs := [PTX.Opnd.reg 9464, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 241) rfl

theorem code_8946 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8946]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6964, some 6965], srcs := [PTX.Opnd.reg 9469] } } :=
  codeSlice_at shardCode_ok (i := 242) rfl

theorem code_8947 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8947]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6966, some 6967], srcs := [PTX.Opnd.reg 9468] } } :=
  codeSlice_at shardCode_ok (i := 243) rfl

theorem code_8948 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8948]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6814 32, off := 32768 }, dsts := [],
          srcs := [PTX.Opnd.reg 6966, PTX.Opnd.reg 6967, PTX.Opnd.reg 6964, PTX.Opnd.reg 6965],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 244) rfl

theorem code_8949 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8949]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6968, some 6969], srcs := [PTX.Opnd.reg 9471] } } :=
  codeSlice_at shardCode_ok (i := 245) rfl

theorem code_8950 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8950]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6970, some 6971], srcs := [PTX.Opnd.reg 9470] } } :=
  codeSlice_at shardCode_ok (i := 246) rfl

theorem code_8951 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8951]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6827 32, off := 32768 }, dsts := [],
          srcs := [PTX.Opnd.reg 6970, PTX.Opnd.reg 6971, PTX.Opnd.reg 6968, PTX.Opnd.reg 6969],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 247) rfl

theorem code_8952 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8952]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6972], srcs := [PTX.Opnd.reg 1629, PTX.Opnd.imm 208] } } :=
  codeSlice_at shardCode_ok (i := 248) rfl

theorem code_8953 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8953]? = some
    { guard := none,
      op := PTX.Op.tcLd [6973, 6974, 6975, 6976, 6977, 6978, 6979, 6980] 6972 (PTX.TcShape.s32x32b)
        none } :=
  codeSlice_at shardCode_ok (i := 249) rfl

theorem code_8954 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8954]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9472],
          srcs := [PTX.Opnd.reg 6979, PTX.Opnd.reg 6980] } } :=
  codeSlice_at shardCode_ok (i := 250) rfl

theorem code_8955 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8955]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9473],
          srcs := [PTX.Opnd.reg 6977, PTX.Opnd.reg 6978] } } :=
  codeSlice_at shardCode_ok (i := 251) rfl

theorem code_8956 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8956]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9474],
          srcs := [PTX.Opnd.reg 6975, PTX.Opnd.reg 6976] } } :=
  codeSlice_at shardCode_ok (i := 252) rfl

theorem code_8957 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8957]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9475],
          srcs := [PTX.Opnd.reg 6973, PTX.Opnd.reg 6974] } } :=
  codeSlice_at shardCode_ok (i := 253) rfl

theorem code_8958 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8958]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 254) rfl

theorem code_8959 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8959]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9476],
          srcs := [PTX.Opnd.reg 9475, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 255) rfl

theorem code_8960 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8960]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9477],
          srcs := [PTX.Opnd.reg 9474, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 256) rfl

theorem code_8961 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8961]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9478],
          srcs := [PTX.Opnd.reg 9473, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 257) rfl

theorem code_8962 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8962]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9479],
          srcs := [PTX.Opnd.reg 9472, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 258) rfl

theorem code_8963 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8963]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6981, some 6982], srcs := [PTX.Opnd.reg 9477] } } :=
  codeSlice_at shardCode_ok (i := 259) rfl

theorem code_8964 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8964]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6983, some 6984], srcs := [PTX.Opnd.reg 9476] } } :=
  codeSlice_at shardCode_ok (i := 260) rfl

theorem code_8965 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8965]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6833 32, off := 32768 }, dsts := [],
          srcs := [PTX.Opnd.reg 6983, PTX.Opnd.reg 6984, PTX.Opnd.reg 6981, PTX.Opnd.reg 6982],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 261) rfl

theorem code_8966 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8966]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6985, some 6986], srcs := [PTX.Opnd.reg 9479] } } :=
  codeSlice_at shardCode_ok (i := 262) rfl

theorem code_8967 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8967]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6987, some 6988], srcs := [PTX.Opnd.reg 9478] } } :=
  codeSlice_at shardCode_ok (i := 263) rfl

theorem code_8968 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8968]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6846 32, off := 32768 }, dsts := [],
          srcs := [PTX.Opnd.reg 6987, PTX.Opnd.reg 6988, PTX.Opnd.reg 6985, PTX.Opnd.reg 6986],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 264) rfl

theorem code_8969 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8969]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 6989], srcs := [PTX.Opnd.reg 1629, PTX.Opnd.imm 216] } } :=
  codeSlice_at shardCode_ok (i := 265) rfl

theorem code_8970 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8970]? = some
    { guard := none,
      op := PTX.Op.tcLd [6990, 6991, 6992, 6993, 6994, 6995, 6996, 6997] 6989 (PTX.TcShape.s32x32b)
        none } :=
  codeSlice_at shardCode_ok (i := 266) rfl

theorem code_8971 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8971]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9480],
          srcs := [PTX.Opnd.reg 6996, PTX.Opnd.reg 6997] } } :=
  codeSlice_at shardCode_ok (i := 267) rfl

theorem code_8972 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8972]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9481],
          srcs := [PTX.Opnd.reg 6994, PTX.Opnd.reg 6995] } } :=
  codeSlice_at shardCode_ok (i := 268) rfl

theorem code_8973 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8973]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9482],
          srcs := [PTX.Opnd.reg 6992, PTX.Opnd.reg 6993] } } :=
  codeSlice_at shardCode_ok (i := 269) rfl

theorem code_8974 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8974]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9483],
          srcs := [PTX.Opnd.reg 6990, PTX.Opnd.reg 6991] } } :=
  codeSlice_at shardCode_ok (i := 270) rfl

theorem code_8975 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8975]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 271) rfl

theorem code_8976 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8976]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9484],
          srcs := [PTX.Opnd.reg 9483, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 272) rfl

theorem code_8977 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8977]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9485],
          srcs := [PTX.Opnd.reg 9482, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 273) rfl

theorem code_8978 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8978]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9486],
          srcs := [PTX.Opnd.reg 9481, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 274) rfl

theorem code_8979 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8979]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9487],
          srcs := [PTX.Opnd.reg 9480, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 275) rfl

theorem code_8980 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8980]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 6998, some 6999], srcs := [PTX.Opnd.reg 9485] } } :=
  codeSlice_at shardCode_ok (i := 276) rfl

theorem code_8981 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8981]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 7000, some 7001], srcs := [PTX.Opnd.reg 9484] } } :=
  codeSlice_at shardCode_ok (i := 277) rfl

theorem code_8982 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8982]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6852 32, off := 32768 }, dsts := [],
          srcs := [PTX.Opnd.reg 7000, PTX.Opnd.reg 7001, PTX.Opnd.reg 6998, PTX.Opnd.reg 6999],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 278) rfl

theorem code_8983 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8983]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 7002, some 7003], srcs := [PTX.Opnd.reg 9487] } } :=
  codeSlice_at shardCode_ok (i := 279) rfl

theorem code_8984 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8984]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 7004, some 7005], srcs := [PTX.Opnd.reg 9486] } } :=
  codeSlice_at shardCode_ok (i := 280) rfl

theorem code_8985 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8985]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6865 32, off := 32768 }, dsts := [],
          srcs := [PTX.Opnd.reg 7004, PTX.Opnd.reg 7005, PTX.Opnd.reg 7002, PTX.Opnd.reg 7003],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 281) rfl

theorem code_8986 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8986]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7006], srcs := [PTX.Opnd.reg 1629, PTX.Opnd.imm 224] } } :=
  codeSlice_at shardCode_ok (i := 282) rfl

theorem code_8987 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8987]? = some
    { guard := none,
      op := PTX.Op.tcLd [7007, 7008, 7009, 7010, 7011, 7012, 7013, 7014] 7006 (PTX.TcShape.s32x32b)
        none } :=
  codeSlice_at shardCode_ok (i := 283) rfl

theorem code_8988 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8988]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9488],
          srcs := [PTX.Opnd.reg 7013, PTX.Opnd.reg 7014] } } :=
  codeSlice_at shardCode_ok (i := 284) rfl

theorem code_8989 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8989]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9489],
          srcs := [PTX.Opnd.reg 7011, PTX.Opnd.reg 7012] } } :=
  codeSlice_at shardCode_ok (i := 285) rfl

theorem code_8990 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8990]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9490],
          srcs := [PTX.Opnd.reg 7009, PTX.Opnd.reg 7010] } } :=
  codeSlice_at shardCode_ok (i := 286) rfl

theorem code_8991 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8991]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9491],
          srcs := [PTX.Opnd.reg 7007, PTX.Opnd.reg 7008] } } :=
  codeSlice_at shardCode_ok (i := 287) rfl

theorem code_8992 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8992]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 288) rfl

theorem code_8993 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8993]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9492],
          srcs := [PTX.Opnd.reg 9491, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 289) rfl

theorem code_8994 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8994]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9493],
          srcs := [PTX.Opnd.reg 9490, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 290) rfl

theorem code_8995 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8995]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9494],
          srcs := [PTX.Opnd.reg 9489, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 291) rfl

theorem code_8996 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8996]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9495],
          srcs := [PTX.Opnd.reg 9488, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 292) rfl

theorem code_8997 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8997]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 7015, some 7016], srcs := [PTX.Opnd.reg 9493] } } :=
  codeSlice_at shardCode_ok (i := 293) rfl

theorem code_8998 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8998]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 7017, some 7018], srcs := [PTX.Opnd.reg 9492] } } :=
  codeSlice_at shardCode_ok (i := 294) rfl

theorem code_8999 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[8999]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6508 32, off := 49152 }, dsts := [],
          srcs := [PTX.Opnd.reg 7017, PTX.Opnd.reg 7018, PTX.Opnd.reg 7015, PTX.Opnd.reg 7016],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 295) rfl

theorem code_9000 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9000]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 7019, some 7020], srcs := [PTX.Opnd.reg 9495] } } :=
  codeSlice_at shardCode_ok (i := 296) rfl

theorem code_9001 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9001]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 7021, some 7022], srcs := [PTX.Opnd.reg 9494] } } :=
  codeSlice_at shardCode_ok (i := 297) rfl

theorem code_9002 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9002]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6808 32, off := 49152 }, dsts := [],
          srcs := [PTX.Opnd.reg 7021, PTX.Opnd.reg 7022, PTX.Opnd.reg 7019, PTX.Opnd.reg 7020],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 298) rfl

theorem code_9003 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9003]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7023], srcs := [PTX.Opnd.reg 1629, PTX.Opnd.imm 232] } } :=
  codeSlice_at shardCode_ok (i := 299) rfl

theorem code_9004 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9004]? = some
    { guard := none,
      op := PTX.Op.tcLd [7024, 7025, 7026, 7027, 7028, 7029, 7030, 7031] 7023 (PTX.TcShape.s32x32b)
        none } :=
  codeSlice_at shardCode_ok (i := 300) rfl

theorem code_9005 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9005]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9496],
          srcs := [PTX.Opnd.reg 7030, PTX.Opnd.reg 7031] } } :=
  codeSlice_at shardCode_ok (i := 301) rfl

theorem code_9006 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9006]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9497],
          srcs := [PTX.Opnd.reg 7028, PTX.Opnd.reg 7029] } } :=
  codeSlice_at shardCode_ok (i := 302) rfl

theorem code_9007 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9007]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9498],
          srcs := [PTX.Opnd.reg 7026, PTX.Opnd.reg 7027] } } :=
  codeSlice_at shardCode_ok (i := 303) rfl

theorem code_9008 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9008]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9499],
          srcs := [PTX.Opnd.reg 7024, PTX.Opnd.reg 7025] } } :=
  codeSlice_at shardCode_ok (i := 304) rfl

theorem code_9009 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9009]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 305) rfl

theorem code_9010 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9010]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9500],
          srcs := [PTX.Opnd.reg 9499, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 306) rfl

theorem code_9011 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9011]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9501],
          srcs := [PTX.Opnd.reg 9498, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 307) rfl

theorem code_9012 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9012]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9502],
          srcs := [PTX.Opnd.reg 9497, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 308) rfl

theorem code_9013 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9013]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9503],
          srcs := [PTX.Opnd.reg 9496, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 309) rfl

theorem code_9014 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9014]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 7032, some 7033], srcs := [PTX.Opnd.reg 9501] } } :=
  codeSlice_at shardCode_ok (i := 310) rfl

theorem code_9015 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9015]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 7034, some 7035], srcs := [PTX.Opnd.reg 9500] } } :=
  codeSlice_at shardCode_ok (i := 311) rfl

theorem code_9016 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9016]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6814 32, off := 49152 }, dsts := [],
          srcs := [PTX.Opnd.reg 7034, PTX.Opnd.reg 7035, PTX.Opnd.reg 7032, PTX.Opnd.reg 7033],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 312) rfl

theorem code_9017 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9017]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 7036, some 7037], srcs := [PTX.Opnd.reg 9503] } } :=
  codeSlice_at shardCode_ok (i := 313) rfl

theorem code_9018 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9018]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 7038, some 7039], srcs := [PTX.Opnd.reg 9502] } } :=
  codeSlice_at shardCode_ok (i := 314) rfl

theorem code_9019 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9019]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6827 32, off := 49152 }, dsts := [],
          srcs := [PTX.Opnd.reg 7038, PTX.Opnd.reg 7039, PTX.Opnd.reg 7036, PTX.Opnd.reg 7037],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 315) rfl

theorem code_9020 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9020]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7040], srcs := [PTX.Opnd.reg 1629, PTX.Opnd.imm 240] } } :=
  codeSlice_at shardCode_ok (i := 316) rfl

theorem code_9021 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9021]? = some
    { guard := none,
      op := PTX.Op.tcLd [7041, 7042, 7043, 7044, 7045, 7046, 7047, 7048] 7040 (PTX.TcShape.s32x32b)
        none } :=
  codeSlice_at shardCode_ok (i := 317) rfl

theorem code_9022 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9022]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9504],
          srcs := [PTX.Opnd.reg 7047, PTX.Opnd.reg 7048] } } :=
  codeSlice_at shardCode_ok (i := 318) rfl

theorem code_9023 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9023]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9505],
          srcs := [PTX.Opnd.reg 7045, PTX.Opnd.reg 7046] } } :=
  codeSlice_at shardCode_ok (i := 319) rfl

theorem code_9024 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9024]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9506],
          srcs := [PTX.Opnd.reg 7043, PTX.Opnd.reg 7044] } } :=
  codeSlice_at shardCode_ok (i := 320) rfl

theorem code_9025 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9025]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9507],
          srcs := [PTX.Opnd.reg 7041, PTX.Opnd.reg 7042] } } :=
  codeSlice_at shardCode_ok (i := 321) rfl

theorem code_9026 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9026]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 322) rfl

theorem code_9027 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9027]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9508],
          srcs := [PTX.Opnd.reg 9507, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 323) rfl

theorem code_9028 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9028]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9509],
          srcs := [PTX.Opnd.reg 9506, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 324) rfl

theorem code_9029 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9029]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9510],
          srcs := [PTX.Opnd.reg 9505, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 325) rfl

theorem code_9030 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9030]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9511],
          srcs := [PTX.Opnd.reg 9504, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 326) rfl

theorem code_9031 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9031]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 7049, some 7050], srcs := [PTX.Opnd.reg 9509] } } :=
  codeSlice_at shardCode_ok (i := 327) rfl

theorem code_9032 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9032]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 7051, some 7052], srcs := [PTX.Opnd.reg 9508] } } :=
  codeSlice_at shardCode_ok (i := 328) rfl

theorem code_9033 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9033]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6833 32, off := 49152 }, dsts := [],
          srcs := [PTX.Opnd.reg 7051, PTX.Opnd.reg 7052, PTX.Opnd.reg 7049, PTX.Opnd.reg 7050],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 329) rfl

theorem code_9034 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9034]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 7053, some 7054], srcs := [PTX.Opnd.reg 9511] } } :=
  codeSlice_at shardCode_ok (i := 330) rfl

theorem code_9035 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9035]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 7055, some 7056], srcs := [PTX.Opnd.reg 9510] } } :=
  codeSlice_at shardCode_ok (i := 331) rfl

theorem code_9036 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9036]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6846 32, off := 49152 }, dsts := [],
          srcs := [PTX.Opnd.reg 7055, PTX.Opnd.reg 7056, PTX.Opnd.reg 7053, PTX.Opnd.reg 7054],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 332) rfl

theorem code_9037 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9037]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7057], srcs := [PTX.Opnd.reg 1629, PTX.Opnd.imm 248] } } :=
  codeSlice_at shardCode_ok (i := 333) rfl

theorem code_9038 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9038]? = some
    { guard := none,
      op := PTX.Op.tcLd [7058, 7059, 7060, 7061, 7062, 7063, 7064, 7065] 7057 (PTX.TcShape.s32x32b)
        none } :=
  codeSlice_at shardCode_ok (i := 334) rfl

theorem code_9039 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9039]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9512],
          srcs := [PTX.Opnd.reg 7064, PTX.Opnd.reg 7065] } } :=
  codeSlice_at shardCode_ok (i := 335) rfl

theorem code_9040 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9040]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9513],
          srcs := [PTX.Opnd.reg 7062, PTX.Opnd.reg 7063] } } :=
  codeSlice_at shardCode_ok (i := 336) rfl

theorem code_9041 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9041]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9514],
          srcs := [PTX.Opnd.reg 7060, PTX.Opnd.reg 7061] } } :=
  codeSlice_at shardCode_ok (i := 337) rfl

theorem code_9042 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9042]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9515],
          srcs := [PTX.Opnd.reg 7058, PTX.Opnd.reg 7059] } } :=
  codeSlice_at shardCode_ok (i := 338) rfl

theorem code_9043 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9043]? = some
    { guard := none, op := PTX.Op.tcWaitLd } :=
  codeSlice_at shardCode_ok (i := 339) rfl

theorem code_9044 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9044]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9516],
          srcs := [PTX.Opnd.reg 9515, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 340) rfl

theorem code_9045 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9045]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9517],
          srcs := [PTX.Opnd.reg 9514, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 341) rfl

theorem code_9046 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9046]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9518],
          srcs := [PTX.Opnd.reg 9513, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 342) rfl

theorem code_9047 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9047]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 9519],
          srcs := [PTX.Opnd.reg 9512, PTX.Opnd.reg 9391] } } :=
  codeSlice_at shardCode_ok (i := 343) rfl

theorem code_9048 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9048]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 7066, some 7067], srcs := [PTX.Opnd.reg 9517] } } :=
  codeSlice_at shardCode_ok (i := 344) rfl

theorem code_9049 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9049]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 7068, some 7069], srcs := [PTX.Opnd.reg 9516] } } :=
  codeSlice_at shardCode_ok (i := 345) rfl

theorem code_9050 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9050]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6852 32, off := 49152 }, dsts := [],
          srcs := [PTX.Opnd.reg 7068, PTX.Opnd.reg 7069, PTX.Opnd.reg 7066, PTX.Opnd.reg 7067],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 346) rfl

theorem code_9051 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9051]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 7070, some 7071], srcs := [PTX.Opnd.reg 9519] } } :=
  codeSlice_at shardCode_ok (i := 347) rfl

theorem code_9052 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9052]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 7072, some 7073], srcs := [PTX.Opnd.reg 9518] } } :=
  codeSlice_at shardCode_ok (i := 348) rfl

theorem code_9053 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9053]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 6865 32, off := 49152 }, dsts := [],
          srcs := [PTX.Opnd.reg 7072, PTX.Opnd.reg 7073, PTX.Opnd.reg 7070, PTX.Opnd.reg 7071],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 349) rfl

theorem code_9054 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9054]? = some
    { guard := none,
      op := PTX.Op.fence (PTX.FenceInstr.proxy
          (PTX.ProxyFence.async (some (PTX.StateSpace.shared (PTX.SharedWindow.cta)))) none
          none) } :=
  codeSlice_at shardCode_ok (i := 350) rfl

theorem code_9055 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9055]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 1615 0 (PTX.Opnd.imm 0) (PTX.Opnd.reg 6498) false true
        (PTX.MbarScope.cta) (some 9520) } :=
  codeSlice_at shardCode_ok (i := 351) rfl

theorem code_9056 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9056]? = some
    { guard := none,
      op := PTX.Op.mbarArrive 2535 216 (PTX.Opnd.imm 0) (PTX.Opnd.reg 6498) false true
        (PTX.MbarScope.cta) (some 9521) } :=
  codeSlice_at shardCode_ok (i := 352) rfl

theorem code_9057 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9057]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.s) 64, src := PTX.DType.int (PTX.IType.s) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 9522, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1634] } } :=
  codeSlice_at shardCode_ok (i := 353) rfl

theorem code_9058 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9058]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 9523],
          srcs := [PTX.Opnd.reg 9605, PTX.Opnd.reg 7501, PTX.Opnd.reg 9522] } } :=
  codeSlice_at shardCode_ok (i := 354) rfl

theorem code_9059 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9059]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 9524], srcs := [PTX.Opnd.reg 9523, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 355) rfl

theorem code_9060 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9060]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 9525], srcs := [PTX.Opnd.reg 7500, PTX.Opnd.reg 9524] } } :=
  codeSlice_at shardCode_ok (i := 356) rfl

theorem code_9061 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9061]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.lg2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 7074], srcs := [PTX.Opnd.reg 6512] } } :=
  codeSlice_at shardCode_ok (i := 357) rfl

theorem code_9062 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9062]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7075],
          srcs := [PTX.Opnd.reg 7134, PTX.Opnd.reg 6513, PTX.Opnd.reg 7074] } } :=
  codeSlice_at shardCode_ok (i := 358) rfl

theorem code_9063 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9063]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 7076], srcs := [PTX.Opnd.reg 7075, PTX.Opnd.f32imm 1060205080] } } :=
  codeSlice_at shardCode_ok (i := 359) rfl

theorem code_9064 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9064]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 1655],
          srcs := [PTX.Opnd.reg 7076, PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 739] } } :=
  codeSlice_at shardCode_ok (i := 360) rfl

theorem code_9065 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9065]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7077], srcs := [PTX.Opnd.reg 1635, PTX.Opnd.reg 5967] } } :=
  codeSlice_at shardCode_ok (i := 361) rfl

theorem code_9066 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9066]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ge) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 741],
          srcs := [PTX.Opnd.reg 1613, PTX.Opnd.reg 7077] } } :=
  codeSlice_at shardCode_ok (i := 362) rfl

theorem code_9067 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9067]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.u) 64, src := PTX.DType.int (PTX.IType.u) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 9526, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 1613] } } :=
  codeSlice_at shardCode_ok (i := 363) rfl

theorem code_9068 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9068]? = some
    { guard := none,
      op := PTX.Op.cvt
        { dst := PTX.DType.int (PTX.IType.s) 64, src := PTX.DType.int (PTX.IType.s) 32, rnd := none,
          ftz := false, sat := false, relu := false, satfinite := false, pzo := false,
          scaled := false, pack := false, d := 9527, ext := PTX.MemExt.same,
          srcs := [PTX.Opnd.reg 5967] } } :=
  codeSlice_at shardCode_ok (i := 364) rfl

theorem code_9069 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9069]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 9528], srcs := [PTX.Opnd.reg 9527, PTX.Opnd.reg 9526] } } :=
  codeSlice_at shardCode_ok (i := 365) rfl

theorem code_9070 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9070]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 64, sat := false,
          dsts := [some 9529], srcs := [PTX.Opnd.reg 9528, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 366) rfl

theorem code_9071 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9071]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7491], srcs := [PTX.Opnd.reg 9525, PTX.Opnd.reg 9529] } } :=
  codeSlice_at shardCode_ok (i := 367) rfl

theorem code_9072 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9072]? = some
    { guard := some (741, false), op := PTX.Op.bra 9074 false } :=
  codeSlice_at shardCode_ok (i := 368) rfl

theorem code_9073 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9073]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7491 64, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 1655], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 369) rfl

theorem code_9074 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9074]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.setp (PTX.FCmp.ord (PTX.Cmp.ne)) none,
          ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [], cmpTy := none, rnd := none,
          mode := PTX.FMode.ieee, ftz := false, sat := false, relu := false, oob := false,
          nanMod := false, xorsign := false, absMod := false, dsts := [some 742],
          srcs := [PTX.Opnd.reg 1653, PTX.Opnd.f32imm 0] } } :=
  codeSlice_at shardCode_ok (i := 370) rfl

theorem code_9075 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9075]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.lg2, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 7078], srcs := [PTX.Opnd.reg 1653] } } :=
  codeSlice_at shardCode_ok (i := 371) rfl

theorem code_9076 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9076]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := false,
          sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
          absMod := false, dsts := [some 7079],
          srcs := [PTX.Opnd.reg 7134, PTX.Opnd.reg 1654, PTX.Opnd.reg 7078] } } :=
  codeSlice_at shardCode_ok (i := 372) rfl

theorem code_9077 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9077]? = some
    { guard := none,
      op := PTX.Op.float
        { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
          cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := false, sat := false,
          relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
          dsts := [some 7080], srcs := [PTX.Opnd.reg 7079, PTX.Opnd.f32imm 1060205080] } } :=
  codeSlice_at shardCode_ok (i := 373) rfl

theorem code_9078 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9078]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.float (PTX.FType.f32), sat := false,
          dsts := [some 1656],
          srcs := [PTX.Opnd.reg 7080, PTX.Opnd.f32imm 4286578688, PTX.Opnd.reg 742] } } :=
  codeSlice_at shardCode_ok (i := 374) rfl

theorem code_9079 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9079]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7081], srcs := [PTX.Opnd.reg 7077, PTX.Opnd.imm (-128)] } } :=
  codeSlice_at shardCode_ok (i := 375) rfl

theorem code_9080 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9080]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ge) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 743],
          srcs := [PTX.Opnd.reg 1613, PTX.Opnd.reg 7081] } } :=
  codeSlice_at shardCode_ok (i := 376) rfl

theorem code_9081 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9081]? = some
    { guard := some (743, false), op := PTX.Op.bra 9083 false } :=
  codeSlice_at shardCode_ok (i := 377) rfl

theorem code_9082 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9082]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7491 64, off := 512 }, dsts := [],
          srcs := [PTX.Opnd.reg 1656], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 378) rfl

theorem code_9083 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9083]? = some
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
                16gmemalign16o1i64div8_0_param_19" false, off := 0 }, dsts := [some 7153],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 379) rfl

theorem code_9084 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9084]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 744],
          srcs := [PTX.Opnd.reg 1616, PTX.Opnd.reg 7153] } } :=
  codeSlice_at shardCode_ok (i := 380) rfl

theorem code_9085 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9085]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7279],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 381) rfl

theorem code_9086 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9086]? = some
    { guard := some (744, false), op := PTX.Op.bra 9090 false } :=
  codeSlice_at shardCode_ok (i := 382) rfl

theorem code_9087 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9087]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 9530], srcs := [PTX.Opnd.reg 1616, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 383) rfl

theorem code_9088 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9088]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 9531], srcs := [PTX.Opnd.reg 7506, PTX.Opnd.reg 9530] } } :=
  codeSlice_at shardCode_ok (i := 384) rfl

theorem code_9089 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9089]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 9531 64, off := 0 }, dsts := [some 7279], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 385) rfl

theorem code_9090 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9090]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.down),
          ty := some (PTX.DType.int (PTX.IType.b) 32), dsts := [some 7082],
          srcs := [PTX.Opnd.reg 7279, PTX.Opnd.imm 1, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 386) rfl

theorem code_9091 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9091]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1657], srcs := [PTX.Opnd.reg 7082, PTX.Opnd.reg 7279] } } :=
  codeSlice_at shardCode_ok (i := 387) rfl

theorem code_9092 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9092]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7282],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 388) rfl

theorem code_9093 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9093]? = some
    { guard := some (685, false), op := PTX.Op.bra 9104 false } :=
  codeSlice_at shardCode_ok (i := 389) rfl

theorem code_9094 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9094]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7083], srcs := [PTX.Opnd.reg 1657, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 390) rfl

theorem code_9095 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9095]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 7084], srcs := [PTX.Opnd.reg 7083, PTX.Opnd.imm 24] } } :=
  codeSlice_at shardCode_ok (i := 391) rfl

theorem code_9096 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9096]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7085], srcs := [PTX.Opnd.reg 1657, PTX.Opnd.reg 7084] } } :=
  codeSlice_at shardCode_ok (i := 392) rfl

theorem code_9097 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9097]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7086], srcs := [PTX.Opnd.reg 7085, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 393) rfl

theorem code_9098 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9098]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7087], srcs := [PTX.Opnd.reg 7085, PTX.Opnd.imm (-256)] } } :=
  codeSlice_at shardCode_ok (i := 394) rfl

theorem code_9099 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9099]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 745],
          srcs := [PTX.Opnd.reg 1657, PTX.Opnd.reg 7087] } } :=
  codeSlice_at shardCode_ok (i := 395) rfl

theorem code_9100 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9100]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 746],
          srcs := [PTX.Opnd.reg 1657, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 396) rfl

theorem code_9101 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9101]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 747],
          srcs := [PTX.Opnd.reg 746, PTX.Opnd.reg 745] } } :=
  codeSlice_at shardCode_ok (i := 397) rfl

theorem code_9102 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9102]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7088],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 747] } } :=
  codeSlice_at shardCode_ok (i := 398) rfl

theorem code_9103 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9103]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7282], srcs := [PTX.Opnd.reg 7086, PTX.Opnd.reg 7088] } } :=
  codeSlice_at shardCode_ok (i := 399) rfl

theorem code_9104 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9104]? = some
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
                16gmemalign16o1i64div8_0_param_17" false, off := 0 }, dsts := [some 7143],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 400) (by kernel_rfl)

theorem code_9105 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9105]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 748], srcs := [PTX.Opnd.reg 1616, PTX.Opnd.imm 15] } } :=
  codeSlice_at shardCode_ok (i := 401) (by kernel_rfl)

theorem code_9106 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9106]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 749], srcs := [PTX.Opnd.reg 1616, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 402) (by kernel_rfl)

theorem code_9107 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9107]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 750], srcs := [PTX.Opnd.reg 1616, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 403) (by kernel_rfl)

theorem code_9108 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9108]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 751], srcs := [PTX.Opnd.reg 1616, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 404) (by kernel_rfl)

theorem code_9109 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9109]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 752], srcs := [PTX.Opnd.reg 1616, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 405) (by kernel_rfl)

theorem code_9110 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9110]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 7089], srcs := [PTX.Opnd.reg 7282, PTX.Opnd.imm 1, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 406) (by kernel_rfl)

theorem code_9111 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9111]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7090],
          srcs := [PTX.Opnd.imm 0, PTX.Opnd.reg 7089, PTX.Opnd.reg 752] } } :=
  codeSlice_at shardCode_ok (i := 407) (by kernel_rfl)

theorem code_9112 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9112]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7091], srcs := [PTX.Opnd.reg 7090, PTX.Opnd.reg 7282] } } :=
  codeSlice_at shardCode_ok (i := 408) (by kernel_rfl)

theorem code_9113 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9113]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 7092], srcs := [PTX.Opnd.reg 7091, PTX.Opnd.imm 2, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 409) (by kernel_rfl)

theorem code_9114 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9114]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7093],
          srcs := [PTX.Opnd.reg 7092, PTX.Opnd.imm 0, PTX.Opnd.reg 751] } } :=
  codeSlice_at shardCode_ok (i := 410) (by kernel_rfl)

theorem code_9115 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9115]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7094], srcs := [PTX.Opnd.reg 7091, PTX.Opnd.reg 7093] } } :=
  codeSlice_at shardCode_ok (i := 411) (by kernel_rfl)

theorem code_9116 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9116]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 7095], srcs := [PTX.Opnd.reg 7094, PTX.Opnd.imm 4, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 412) (by kernel_rfl)

theorem code_9117 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9117]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7096],
          srcs := [PTX.Opnd.reg 7095, PTX.Opnd.imm 0, PTX.Opnd.reg 750] } } :=
  codeSlice_at shardCode_ok (i := 413) (by kernel_rfl)

theorem code_9118 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9118]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7097], srcs := [PTX.Opnd.reg 7094, PTX.Opnd.reg 7096] } } :=
  codeSlice_at shardCode_ok (i := 414) (by kernel_rfl)

theorem code_9119 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9119]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 7098], srcs := [PTX.Opnd.reg 7097, PTX.Opnd.imm 8, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 415) (by kernel_rfl)

theorem code_9120 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9120]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7099],
          srcs := [PTX.Opnd.reg 7098, PTX.Opnd.imm 0, PTX.Opnd.reg 749] } } :=
  codeSlice_at shardCode_ok (i := 416) (by kernel_rfl)

theorem code_9121 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9121]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7100], srcs := [PTX.Opnd.reg 7097, PTX.Opnd.reg 7099] } } :=
  codeSlice_at shardCode_ok (i := 417) (by kernel_rfl)

theorem code_9122 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9122]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 7101], srcs := [PTX.Opnd.reg 7100, PTX.Opnd.imm 16, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 418) (by kernel_rfl)

theorem code_9123 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9123]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7102],
          srcs := [PTX.Opnd.reg 7101, PTX.Opnd.imm 0, PTX.Opnd.reg 748] } } :=
  codeSlice_at shardCode_ok (i := 419) (by kernel_rfl)

theorem code_9124 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9124]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7283], srcs := [PTX.Opnd.reg 7100, PTX.Opnd.reg 7102] } } :=
  codeSlice_at shardCode_ok (i := 420) (by kernel_rfl)

theorem code_9125 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9125]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 7284], srcs := [PTX.Opnd.reg 7283, PTX.Opnd.imm 31, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 421) (by kernel_rfl)

theorem code_9126 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9126]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7286], srcs := [PTX.Opnd.reg 7284, PTX.Opnd.reg 7143] } } :=
  codeSlice_at shardCode_ok (i := 422) (by kernel_rfl)

theorem code_9127 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9127]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 753],
          srcs := [PTX.Opnd.reg 7286, PTX.Opnd.reg 1618] } } :=
  codeSlice_at shardCode_ok (i := 423) (by kernel_rfl)

theorem code_9128 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9128]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7285],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 424) (by kernel_rfl)

theorem code_9129 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9129]? = some
    { guard := some (753, false), op := PTX.Op.bra 9187 false } :=
  codeSlice_at shardCode_ok (i := 425) (by kernel_rfl)

theorem code_9130 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9130]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1658], srcs := [PTX.Opnd.reg 1618, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 426) (by kernel_rfl)

theorem code_9131 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9131]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7285],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 427) (by kernel_rfl)

theorem code_9132 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9132]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7280],
          srcs := [PTX.Opnd.reg 7286] } } :=
  codeSlice_at shardCode_ok (i := 428) (by kernel_rfl)

theorem code_9133 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9133]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1659], srcs := [PTX.Opnd.reg 7285, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 429) (by kernel_rfl)

theorem code_9134 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9134]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ge) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 754],
          srcs := [PTX.Opnd.reg 1659, PTX.Opnd.reg 7153] } } :=
  codeSlice_at shardCode_ok (i := 430) (by kernel_rfl)

theorem code_9135 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9135]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.min false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7285], srcs := [PTX.Opnd.reg 1659, PTX.Opnd.reg 7153] } } :=
  codeSlice_at shardCode_ok (i := 431) (by kernel_rfl)

theorem code_9136 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9136]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7286],
          srcs := [PTX.Opnd.reg 1658] } } :=
  codeSlice_at shardCode_ok (i := 432) (by kernel_rfl)

theorem code_9137 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9137]? = some
    { guard := some (754, false), op := PTX.Op.bra 9184 false } :=
  codeSlice_at shardCode_ok (i := 433) (by kernel_rfl)

theorem code_9138 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9138]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1660], srcs := [PTX.Opnd.reg 1659, PTX.Opnd.reg 1616] } } :=
  codeSlice_at shardCode_ok (i := 434) (by kernel_rfl)

theorem code_9139 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9139]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 755],
          srcs := [PTX.Opnd.reg 1660, PTX.Opnd.reg 7153] } } :=
  codeSlice_at shardCode_ok (i := 435) (by kernel_rfl)

theorem code_9140 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9140]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7281],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 436) (by kernel_rfl)

theorem code_9141 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9141]? = some
    { guard := some (755, false), op := PTX.Op.bra 9145 false } :=
  codeSlice_at shardCode_ok (i := 437) (by kernel_rfl)

theorem code_9142 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9142]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 9532], srcs := [PTX.Opnd.reg 1660, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 438) (by kernel_rfl)

theorem code_9143 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9143]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 9533], srcs := [PTX.Opnd.reg 7506, PTX.Opnd.reg 9532] } } :=
  codeSlice_at shardCode_ok (i := 439) (by kernel_rfl)

theorem code_9144 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9144]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 9533 64, off := 0 }, dsts := [some 7281], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 440) (by kernel_rfl)

theorem code_9145 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9145]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 756], srcs := [PTX.Opnd.reg 1616, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 441) (by kernel_rfl)

theorem code_9146 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9146]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.down),
          ty := some (PTX.DType.int (PTX.IType.b) 32), dsts := [some 7103],
          srcs := [PTX.Opnd.reg 7281, PTX.Opnd.imm 1, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 442) (by kernel_rfl)

theorem code_9147 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9147]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1661], srcs := [PTX.Opnd.reg 7103, PTX.Opnd.reg 7281] } } :=
  codeSlice_at shardCode_ok (i := 443) (by kernel_rfl)

theorem code_9148 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9148]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ge) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 757],
          srcs := [PTX.Opnd.reg 1660, PTX.Opnd.reg 7153] } } :=
  codeSlice_at shardCode_ok (i := 444) (by kernel_rfl)

theorem code_9149 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9149]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7282],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 445) (by kernel_rfl)

theorem code_9150 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9150]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.pred, sat := false, dsts := [some 758],
          srcs := [PTX.Opnd.reg 756, PTX.Opnd.reg 757] } } :=
  codeSlice_at shardCode_ok (i := 446) (by kernel_rfl)

theorem code_9151 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9151]? = some
    { guard := some (758, false), op := PTX.Op.bra 9162 false } :=
  codeSlice_at shardCode_ok (i := 447) (by kernel_rfl)

theorem code_9152 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9152]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7104], srcs := [PTX.Opnd.reg 1661, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 448) (by kernel_rfl)

theorem code_9153 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9153]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 7105], srcs := [PTX.Opnd.reg 7104, PTX.Opnd.imm 24] } } :=
  codeSlice_at shardCode_ok (i := 449) (by kernel_rfl)

theorem code_9154 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9154]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7106], srcs := [PTX.Opnd.reg 1661, PTX.Opnd.reg 7105] } } :=
  codeSlice_at shardCode_ok (i := 450) (by kernel_rfl)

theorem code_9155 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9155]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7107], srcs := [PTX.Opnd.reg 7106, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 451) (by kernel_rfl)

theorem code_9156 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9156]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7108], srcs := [PTX.Opnd.reg 7106, PTX.Opnd.imm (-256)] } } :=
  codeSlice_at shardCode_ok (i := 452) (by kernel_rfl)

theorem code_9157 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9157]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 759],
          srcs := [PTX.Opnd.reg 1661, PTX.Opnd.reg 7108] } } :=
  codeSlice_at shardCode_ok (i := 453) (by kernel_rfl)

theorem code_9158 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9158]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 760],
          srcs := [PTX.Opnd.reg 1661, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 454) (by kernel_rfl)

theorem code_9159 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9159]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 761],
          srcs := [PTX.Opnd.reg 760, PTX.Opnd.reg 759] } } :=
  codeSlice_at shardCode_ok (i := 455) (by kernel_rfl)

theorem code_9160 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9160]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7109],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 761] } } :=
  codeSlice_at shardCode_ok (i := 456) (by kernel_rfl)

theorem code_9161 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9161]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7282], srcs := [PTX.Opnd.reg 7107, PTX.Opnd.reg 7109] } } :=
  codeSlice_at shardCode_ok (i := 457) (by kernel_rfl)

theorem code_9162 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9162]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 762], srcs := [PTX.Opnd.reg 1616, PTX.Opnd.imm 15] } } :=
  codeSlice_at shardCode_ok (i := 458) (by kernel_rfl)

theorem code_9163 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9163]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 763], srcs := [PTX.Opnd.reg 1616, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 459) (by kernel_rfl)

theorem code_9164 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9164]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 764], srcs := [PTX.Opnd.reg 1616, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 460) (by kernel_rfl)

theorem code_9165 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9165]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
          sat := false, dsts := [some 765], srcs := [PTX.Opnd.reg 1616, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 461) (by kernel_rfl)

theorem code_9166 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9166]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 766], srcs := [PTX.Opnd.reg 1616, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 462) (by kernel_rfl)

theorem code_9167 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9167]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 7110], srcs := [PTX.Opnd.reg 7282, PTX.Opnd.imm 1, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 463) (by kernel_rfl)

theorem code_9168 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9168]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7111],
          srcs := [PTX.Opnd.imm 0, PTX.Opnd.reg 7110, PTX.Opnd.reg 766] } } :=
  codeSlice_at shardCode_ok (i := 464) (by kernel_rfl)

theorem code_9169 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9169]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7112], srcs := [PTX.Opnd.reg 7111, PTX.Opnd.reg 7282] } } :=
  codeSlice_at shardCode_ok (i := 465) (by kernel_rfl)

theorem code_9170 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9170]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 7113], srcs := [PTX.Opnd.reg 7112, PTX.Opnd.imm 2, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 466) (by kernel_rfl)

theorem code_9171 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9171]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7114],
          srcs := [PTX.Opnd.reg 7113, PTX.Opnd.imm 0, PTX.Opnd.reg 765] } } :=
  codeSlice_at shardCode_ok (i := 467) (by kernel_rfl)

theorem code_9172 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9172]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7115], srcs := [PTX.Opnd.reg 7112, PTX.Opnd.reg 7114] } } :=
  codeSlice_at shardCode_ok (i := 468) (by kernel_rfl)

theorem code_9173 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9173]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 7116], srcs := [PTX.Opnd.reg 7115, PTX.Opnd.imm 4, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 469) (by kernel_rfl)

theorem code_9174 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9174]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7117],
          srcs := [PTX.Opnd.reg 7116, PTX.Opnd.imm 0, PTX.Opnd.reg 764] } } :=
  codeSlice_at shardCode_ok (i := 470) (by kernel_rfl)

theorem code_9175 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9175]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7118], srcs := [PTX.Opnd.reg 7115, PTX.Opnd.reg 7117] } } :=
  codeSlice_at shardCode_ok (i := 471) (by kernel_rfl)

theorem code_9176 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9176]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 7119], srcs := [PTX.Opnd.reg 7118, PTX.Opnd.imm 8, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 472) (by kernel_rfl)

theorem code_9177 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9177]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7120],
          srcs := [PTX.Opnd.reg 7119, PTX.Opnd.imm 0, PTX.Opnd.reg 763] } } :=
  codeSlice_at shardCode_ok (i := 473) (by kernel_rfl)

theorem code_9178 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9178]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7121], srcs := [PTX.Opnd.reg 7118, PTX.Opnd.reg 7120] } } :=
  codeSlice_at shardCode_ok (i := 474) (by kernel_rfl)

theorem code_9179 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9179]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.up), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 7122], srcs := [PTX.Opnd.reg 7121, PTX.Opnd.imm 16, PTX.Opnd.imm 0],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 475) (by kernel_rfl)

theorem code_9180 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9180]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7123],
          srcs := [PTX.Opnd.reg 7122, PTX.Opnd.imm 0, PTX.Opnd.reg 762] } } :=
  codeSlice_at shardCode_ok (i := 476) (by kernel_rfl)

theorem code_9181 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9181]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7283], srcs := [PTX.Opnd.reg 7121, PTX.Opnd.reg 7123] } } :=
  codeSlice_at shardCode_ok (i := 477) (by kernel_rfl)

theorem code_9182 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9182]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 7284], srcs := [PTX.Opnd.reg 7283, PTX.Opnd.imm 31, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 478) (by kernel_rfl)

theorem code_9183 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9183]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7286],
          srcs := [PTX.Opnd.reg 7284, PTX.Opnd.reg 7143, PTX.Opnd.reg 7280] } } :=
  codeSlice_at shardCode_ok (i := 479) (by kernel_rfl)

theorem code_9184 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9184]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.le) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 767],
          srcs := [PTX.Opnd.reg 7286, PTX.Opnd.reg 1618] } } :=
  codeSlice_at shardCode_ok (i := 480) (by kernel_rfl)

theorem code_9185 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9185]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7280],
          srcs := [PTX.Opnd.reg 7286] } } :=
  codeSlice_at shardCode_ok (i := 481) (by kernel_rfl)

theorem code_9186 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9186]? = some
    { guard := some (767, false), op := PTX.Op.bra 9133 false } :=
  codeSlice_at shardCode_ok (i := 482) (by kernel_rfl)

theorem code_9187 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9187]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ge) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 768],
          srcs := [PTX.Opnd.reg 7285, PTX.Opnd.reg 7153] } } :=
  codeSlice_at shardCode_ok (i := 483) (by kernel_rfl)

theorem code_9188 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9188]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7287],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 484) (by kernel_rfl)

theorem code_9189 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9189]? = some
    { guard := some (768, false), op := PTX.Op.bra 9201 false } :=
  codeSlice_at shardCode_ok (i := 485) (by kernel_rfl)

theorem code_9190 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9190]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7124], srcs := [PTX.Opnd.reg 7284, PTX.Opnd.reg 7143] } } :=
  codeSlice_at shardCode_ok (i := 486) (by kernel_rfl)

theorem code_9191 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9191]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7125], srcs := [PTX.Opnd.reg 7286, PTX.Opnd.reg 7124] } } :=
  codeSlice_at shardCode_ok (i := 487) (by kernel_rfl)

theorem code_9192 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9192]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7126],
          srcs := [PTX.Opnd.reg 7283, PTX.Opnd.reg 7143, PTX.Opnd.reg 7125] } } :=
  codeSlice_at shardCode_ok (i := 488) (by kernel_rfl)

theorem code_9193 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9193]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.le) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 769],
          srcs := [PTX.Opnd.reg 7126, PTX.Opnd.reg 1618] } } :=
  codeSlice_at shardCode_ok (i := 489) (by kernel_rfl)

theorem code_9194 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9194]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.vote (PTX.VoteMode.ballot) false,
          ty := some (PTX.DType.int (PTX.IType.b) 32), dsts := [some 7127],
          srcs := [PTX.Opnd.reg 769], mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 490) (by kernel_rfl)

theorem code_9195 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9195]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.popc, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1662], srcs := [PTX.Opnd.reg 7127] } } :=
  codeSlice_at shardCode_ok (i := 491) (by kernel_rfl)

theorem code_9196 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9196]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 770], srcs := [PTX.Opnd.reg 7127, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 492) (by kernel_rfl)

theorem code_9197 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9197]? = some
    { guard := some (770, false), op := PTX.Op.bra 9200 false } :=
  codeSlice_at shardCode_ok (i := 493) (by kernel_rfl)

theorem code_9198 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9198]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7128], srcs := [PTX.Opnd.reg 1662, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 494) (by kernel_rfl)

theorem code_9199 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9199]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 7129], srcs := [PTX.Opnd.reg 7283, PTX.Opnd.reg 7128, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 495) (by kernel_rfl)

theorem code_9200 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9200]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 7130], srcs := [PTX.Opnd.reg 7282, PTX.Opnd.reg 1662, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 496) (by kernel_rfl)

theorem code_9201 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9201]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9892 7131 0 (PTX.Opnd.reg 7287) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 497) (by kernel_rfl)

theorem code_9202 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9202]? = some
    { guard := some (9892, false), op := PTX.Op.bra 9204 true } :=
  codeSlice_at shardCode_ok (i := 498) (by kernel_rfl)

theorem code_9203 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9203]? = some
    { guard := none, op := PTX.Op.bra 9201 true } :=
  codeSlice_at shardCode_ok (i := 499) (by kernel_rfl)

theorem code_9204 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9204]? = some
    { guard := none, op := PTX.Op.barArrive (PTX.Opnd.imm 2) (PTX.Opnd.imm 416) true } :=
  codeSlice_at shardCode_ok (i := 500) (by kernel_rfl)

theorem code_9205 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[9205]? = some
    { guard := none, op := PTX.Op.ret } :=
  codeSlice_at shardCode_ok (i := 501) (by kernel_rfl)

end PTX.Kernels.TmlFa4Fwd.Flow

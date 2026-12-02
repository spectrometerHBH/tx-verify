-- SPDX-License-Identifier: Apache-2.0
module

import Tactics.KernelRfl
public import Kernels.RmsNorm.Proof.Cert.Shard0

@[expose] public section

namespace PTX.Kernels.RmsNorm.Proof.Cert
open PTX PTX.V5.Cert PTX.Kernels.RmsNorm.Proof.Shard0

theorem code_shfl_0 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_shfl_0]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 46, some 1], srcs := [PTX.Opnd.reg 43, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } }) :=
  codeTable_at siteTable_ok (i := 0) rfl

theorem code_load_0 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_load_0]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 287 64, off := 0 },
          dsts := [some 53, some 54, some 55, some 56], srcs := [], mmio := false } }) :=
  codeTable_at siteTable_ok (i := 1) rfl

theorem code_store_0 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_store_0]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.float (PTX.FType.f32), vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 161 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 65, PTX.Opnd.reg 66, PTX.Opnd.reg 67, PTX.Opnd.reg 68],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 2) rfl

theorem code_store_1 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_store_1]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.float (PTX.FType.f32), vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 166 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 69, PTX.Opnd.reg 70, PTX.Opnd.reg 71, PTX.Opnd.reg 72],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 3) rfl

theorem code_load_1 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_load_1]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 288 64, off := 0 },
          dsts := [some 73, some 74, some 75, some 76], srcs := [], mmio := false } }) :=
  codeTable_at siteTable_ok (i := 4) rfl

theorem code_store_2 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_store_2]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.float (PTX.FType.f32), vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 219 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 85, PTX.Opnd.reg 86, PTX.Opnd.reg 87, PTX.Opnd.reg 88],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 5) rfl

theorem code_store_3 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_store_3]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.float (PTX.FType.f32), vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 224 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 89, PTX.Opnd.reg 90, PTX.Opnd.reg 91, PTX.Opnd.reg 92],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 6) rfl

theorem code_shfl_1 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_shfl_1]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.bfly),
          ty := some (PTX.DType.int (PTX.IType.b) 32), dsts := [some 93],
          srcs := [PTX.Opnd.reg 94, PTX.Opnd.reg 95, PTX.Opnd.reg 96],
          mask := some (PTX.Opnd.reg 97) } }) :=
  codeTable_at siteTable_ok (i := 7) rfl

theorem code_shfl_2 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_shfl_2]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.bfly),
          ty := some (PTX.DType.int (PTX.IType.b) 32), dsts := [some 98],
          srcs := [PTX.Opnd.reg 99, PTX.Opnd.reg 100, PTX.Opnd.reg 96],
          mask := some (PTX.Opnd.reg 97) } }) :=
  codeTable_at siteTable_ok (i := 8) rfl

theorem code_shfl_3 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_shfl_3]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.bfly),
          ty := some (PTX.DType.int (PTX.IType.b) 32), dsts := [some 101],
          srcs := [PTX.Opnd.reg 102, PTX.Opnd.reg 103, PTX.Opnd.reg 96],
          mask := some (PTX.Opnd.reg 97) } }) :=
  codeTable_at siteTable_ok (i := 9) rfl

theorem code_shfl_4 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_shfl_4]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.bfly),
          ty := some (PTX.DType.int (PTX.IType.b) 32), dsts := [some 104],
          srcs := [PTX.Opnd.reg 105, PTX.Opnd.reg 106, PTX.Opnd.reg 96],
          mask := some (PTX.Opnd.reg 97) } }) :=
  codeTable_at siteTable_ok (i := 10) rfl

theorem code_shfl_5 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_shfl_5]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.bfly),
          ty := some (PTX.DType.int (PTX.IType.b) 32), dsts := [some 107],
          srcs := [PTX.Opnd.reg 108, PTX.Opnd.reg 109, PTX.Opnd.reg 96],
          mask := some (PTX.Opnd.reg 97) } }) :=
  codeTable_at siteTable_ok (i := 11) rfl

theorem code_store_4 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_store_4]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.float (PTX.FType.f32), vec := 1,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 125 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 126], mmio := false } }) :=
  codeTable_at siteTable_ok (i := 12) rfl

theorem code_bar_0 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_bar_0]? = some
    ({ guard := none, op := PTX.Op.barSyncN (PTX.Opnd.reg 127) (PTX.Opnd.reg 128) true }) :=
  codeTable_at siteTable_ok (i := 13) rfl

theorem code_load_2 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_load_2]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.float (PTX.FType.f32), vec := 1,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 130 32, off := 0 }, dsts := [some 281], srcs := [],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 14) rfl

theorem code_shfl_6 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_shfl_6]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.bfly),
          ty := some (PTX.DType.int (PTX.IType.b) 32), dsts := [some 134],
          srcs := [PTX.Opnd.reg 281, PTX.Opnd.reg 135, PTX.Opnd.reg 136],
          mask := some (PTX.Opnd.reg 137) } }) :=
  codeTable_at siteTable_ok (i := 15) rfl

theorem code_shfl_7 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_shfl_7]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.bfly),
          ty := some (PTX.DType.int (PTX.IType.b) 32), dsts := [some 138],
          srcs := [PTX.Opnd.reg 139, PTX.Opnd.reg 140, PTX.Opnd.reg 136],
          mask := some (PTX.Opnd.reg 137) } }) :=
  codeTable_at siteTable_ok (i := 16) rfl

theorem code_shfl_8 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_shfl_8]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.bfly),
          ty := some (PTX.DType.int (PTX.IType.b) 32), dsts := [some 141],
          srcs := [PTX.Opnd.reg 142, PTX.Opnd.reg 143, PTX.Opnd.reg 136],
          mask := some (PTX.Opnd.reg 137) } }) :=
  codeTable_at siteTable_ok (i := 17) rfl

theorem code_shfl_9 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_shfl_9]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.bfly),
          ty := some (PTX.DType.int (PTX.IType.b) 32), dsts := [some 144],
          srcs := [PTX.Opnd.reg 145, PTX.Opnd.reg 146, PTX.Opnd.reg 136],
          mask := some (PTX.Opnd.reg 137) } }) :=
  codeTable_at siteTable_ok (i := 18) rfl

theorem code_shfl_10 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_shfl_10]? = some (
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.bfly),
          ty := some (PTX.DType.int (PTX.IType.b) 32), dsts := [some 147],
          srcs := [PTX.Opnd.reg 148, PTX.Opnd.reg 149, PTX.Opnd.reg 136],
          mask := some (PTX.Opnd.reg 137) } }) :=
  codeTable_at siteTable_ok (i := 19) rfl

theorem code_store_5 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_store_5]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.float (PTX.FType.f32), vec := 1,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 150 32, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 151], mmio := false } }) :=
  codeTable_at siteTable_ok (i := 20) rfl

theorem code_bar_1 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_bar_1]? = some
    ({ guard := none, op := PTX.Op.barSyncN (PTX.Opnd.reg 153) (PTX.Opnd.reg 154) true }) :=
  codeTable_at siteTable_ok (i := 21) rfl

theorem code_load_3 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_load_3]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.float (PTX.FType.f32), vec := 1,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 156 32, off := 0 }, dsts := [some 155], srcs := [],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 22) rfl

theorem code_load_4 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_load_4]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 290 64, off := 0 },
          dsts := [some 167, some 170, some 173, some 176], srcs := [], mmio := false } }) :=
  codeTable_at siteTable_ok (i := 23) rfl

theorem code_load_5 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_load_5]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.float (PTX.FType.f32), vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 161 32, off := 0 },
          dsts := [some 157, some 158, some 159, some 160], srcs := [], mmio := false } }) :=
  codeTable_at siteTable_ok (i := 24) rfl

theorem code_load_6 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_load_6]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.float (PTX.FType.f32), vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 166 32, off := 0 },
          dsts := [some 162, some 163, some 164, some 165], srcs := [], mmio := false } }) :=
  codeTable_at siteTable_ok (i := 25) rfl

theorem code_store_6 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_store_6]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.store, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 312 64, off := 0 }, dsts := [],
          srcs := [PTX.Opnd.reg 211, PTX.Opnd.reg 212, PTX.Opnd.reg 213, PTX.Opnd.reg 214],
          mmio := false } }) :=
  codeTable_at siteTable_ok (i := 26) rfl

theorem code_load_7 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_load_7]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 4, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 313 64, off := 0 },
          dsts := [some 225, some 228, some 231, some 234], srcs := [], mmio := false } }) :=
  codeTable_at siteTable_ok (i := 27) rfl

theorem code_load_8 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_load_8]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.float (PTX.FType.f32), vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 219 32, off := 0 },
          dsts := [some 215, some 216, some 217, some 218], srcs := [], mmio := false } }) :=
  codeTable_at siteTable_ok (i := 28) rfl

theorem code_load_9 : PTX.Kernels.RmsNorm.Decoded.kernel.code[pc_load_9]? = some (
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.float (PTX.FType.f32), vec := 4,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 224 32, off := 0 },
          dsts := [some 220, some 221, some 222, some 223], srcs := [], mmio := false } }) :=
  codeTable_at siteTable_ok (i := 29) rfl

abbrev pc_path_entry_0 : Nat := 0
def path_entry_0 : List (Nat × Instr) := [(0,
      { guard := none,
        op := PTX.Op.mem
          { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
            scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
            nc := false, noftz := false,
            hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
            addr := { base := PTX.AddrBase.param "rmsnorm_kernel_param_0" false, off := 0 },
            dsts := [some 283], srcs := [], mmio := false } }), (1,
      { guard := none,
        op := PTX.Op.mem
          { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
            scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
            nc := false, noftz := false,
            hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
            addr := { base := PTX.AddrBase.param "rmsnorm_kernel_param_1" false, off := 0 },
            dsts := [some 284], srcs := [], mmio := false } }), (2,
      { guard := none,
        op := PTX.Op.mem
          { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
            scope := none, elem := PTX.DType.int (PTX.IType.b) 64, vec := 1, ext := PTX.MemExt.same,
            nc := false, noftz := false,
            hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
            addr := { base := PTX.AddrBase.param "rmsnorm_kernel_param_2" false, off := 0 },
            dsts := [some 285], srcs := [], mmio := false } }), (3,
      { guard := none,
        op := PTX.Op.mem
          { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
            scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
            nc := false, noftz := false,
            hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
            addr := { base := PTX.AddrBase.param "rmsnorm_kernel_param_3" false, off := 0 },
            dsts := [some 45], srcs := [], mmio := false } }), (4,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 42],
            srcs := [PTX.Opnd.sreg { name := PTX.SRegName.tid, dim := some (PTX.Dim.x) }] } }), (5,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
            dsts := [some 43], srcs := [PTX.Opnd.reg 42, PTX.Opnd.imm 5] } })]
theorem path_entry_0_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_0 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [0, 1, 2, 3, 4, 5]) (by kernel_rfl)

abbrev pc_path_entry_1 : Nat := 7
def path_entry_1 : List (Nat × Instr) := [(7,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.u) 32, dsts := [some 280],
            srcs := [PTX.Opnd.sreg { name := PTX.SRegName.ctaid, dim := some (PTX.Dim.x) }] } }),
    (8,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.setp (PTX.Cmp.ge) none, ty := PTX.DType.int (PTX.IType.s) 32,
            sat := false, dsts := [some 2], srcs := [PTX.Opnd.reg 280, PTX.Opnd.reg 45] } }), (9,
      { guard := some (2, false), op := PTX.Op.bra 294 false })]
theorem path_entry_1_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_1 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [7, 8, 9]) (by kernel_rfl)

abbrev pc_path_entry_2 : Nat := 10
def path_entry_2 : List (Nat × Instr) := [(10,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
            dsts := [some 47], srcs := [PTX.Opnd.reg 42, PTX.Opnd.imm 3] } }), (11,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
            dsts := [some 44], srcs := [PTX.Opnd.reg 42, PTX.Opnd.imm 31] } }), (12,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
            dsts := [some 48], srcs := [PTX.Opnd.reg 43, PTX.Opnd.imm 2] } }), (13,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 49],
            srcs := [PTX.Opnd.sharedSym 0] } }), (14,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
            dsts := [some 50], srcs := [PTX.Opnd.reg 49, PTX.Opnd.reg 48] } }), (15,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
            dsts := [some 125], srcs := [PTX.Opnd.reg 50, PTX.Opnd.imm 16384] } }), (16,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 32,
            sat := false, dsts := [some 286], srcs := [PTX.Opnd.reg 47, PTX.Opnd.imm 2] } }), (17,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
            dsts := [some 290], srcs := [PTX.Opnd.reg 285, PTX.Opnd.reg 286] } }), (18,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
            dsts := [some 51], srcs := [PTX.Opnd.reg 42, PTX.Opnd.imm 5] } }), (19,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
            dsts := [some 161], srcs := [PTX.Opnd.reg 49, PTX.Opnd.reg 51] } }), (20,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
            dsts := [some 166], srcs := [PTX.Opnd.reg 161, PTX.Opnd.imm 16] } }), (21,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
            dsts := [some 219], srcs := [PTX.Opnd.reg 161, PTX.Opnd.imm 8192] } }), (22,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
            dsts := [some 224], srcs := [PTX.Opnd.reg 161, PTX.Opnd.imm 8208] } }), (23,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
            dsts := [some 52], srcs := [PTX.Opnd.reg 280, PTX.Opnd.imm 12] } }), (24,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
            dsts := [some 279], srcs := [PTX.Opnd.reg 52, PTX.Opnd.reg 47] } }), (25,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
            dsts := [some 313], srcs := [PTX.Opnd.reg 290, PTX.Opnd.imm 4096] } })]
theorem path_entry_2_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_2 :=
  checkCodeTable_of_slice_extractAt shardCode_ok
      (pcs := [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]) (by kernel_rfl)

abbrev pc_path_entry_3 : Nat := 26
def path_entry_3 : List (Nat × Instr) := [(26,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
            sat := false, dsts := [some 3], srcs := [PTX.Opnd.reg 44, PTX.Opnd.imm 0] } }), (27,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.u) 32,
            sat := false, dsts := [some 289], srcs := [PTX.Opnd.reg 279, PTX.Opnd.imm 2] } }), (28,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
            dsts := [some 287], srcs := [PTX.Opnd.reg 283, PTX.Opnd.reg 289] } })]
theorem path_entry_3_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_3 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [26, 27, 28]) (by kernel_rfl)

abbrev pc_path_entry_4 : Nat := 30
def path_entry_4 : List (Nat × Instr) := [(30,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
            dsts := [some 9, some 10], srcs := [PTX.Opnd.reg 53] } }), (31,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 57, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 9] } }), (32,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 58, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 10] } }), (33,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
            dsts := [some 11, some 12], srcs := [PTX.Opnd.reg 54] } }), (34,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 59, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 11] } }), (35,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 60, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 12] } }), (36,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
            dsts := [some 13, some 14], srcs := [PTX.Opnd.reg 55] } }), (37,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 61, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 13] } }), (38,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 62, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 14] } }), (39,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
            dsts := [some 15, some 16], srcs := [PTX.Opnd.reg 56] } }), (40,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 63, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 15] } }), (41,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 64, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 16] } }), (42,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 110],
            srcs := [PTX.Opnd.reg 57, PTX.Opnd.reg 57, PTX.Opnd.f32imm 0] } }), (43,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 65],
            srcs := [PTX.Opnd.reg 57] } }), (44,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 111],
            srcs := [PTX.Opnd.reg 58, PTX.Opnd.reg 58, PTX.Opnd.reg 110] } }), (45,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 66],
            srcs := [PTX.Opnd.reg 58] } }), (46,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 112],
            srcs := [PTX.Opnd.reg 59, PTX.Opnd.reg 59, PTX.Opnd.reg 111] } }), (47,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 67],
            srcs := [PTX.Opnd.reg 59] } }), (48,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 113],
            srcs := [PTX.Opnd.reg 60, PTX.Opnd.reg 60, PTX.Opnd.reg 112] } }), (49,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 68],
            srcs := [PTX.Opnd.reg 60] } }), (50,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 114],
            srcs := [PTX.Opnd.reg 61, PTX.Opnd.reg 61, PTX.Opnd.reg 113] } }), (51,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 69],
            srcs := [PTX.Opnd.reg 61] } }), (52,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 115],
            srcs := [PTX.Opnd.reg 62, PTX.Opnd.reg 62, PTX.Opnd.reg 114] } }), (53,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 70],
            srcs := [PTX.Opnd.reg 62] } }), (54,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 116],
            srcs := [PTX.Opnd.reg 63, PTX.Opnd.reg 63, PTX.Opnd.reg 115] } }), (55,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 71],
            srcs := [PTX.Opnd.reg 63] } }), (56,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 117],
            srcs := [PTX.Opnd.reg 64, PTX.Opnd.reg 64, PTX.Opnd.reg 116] } }), (57,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 72],
            srcs := [PTX.Opnd.reg 64] } })]
theorem path_entry_4_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_4 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
        40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57]) (by kernel_rfl)

abbrev pc_path_entry_5 : Nat := 60
def path_entry_5 : List (Nat × Instr) := [(60,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
            dsts := [some 288], srcs := [PTX.Opnd.reg 287, PTX.Opnd.imm 4096] } })]
theorem path_entry_5_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_5 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [60]) (by kernel_rfl)

abbrev pc_path_entry_6 : Nat := 62
def path_entry_6 : List (Nat × Instr) := [(62,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
            dsts := [some 17, some 18], srcs := [PTX.Opnd.reg 73] } }), (63,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 77, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 17] } }), (64,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 78, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 18] } }), (65,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
            dsts := [some 19, some 20], srcs := [PTX.Opnd.reg 74] } }), (66,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 79, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 19] } }), (67,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 80, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 20] } }), (68,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
            dsts := [some 21, some 22], srcs := [PTX.Opnd.reg 75] } }), (69,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 81, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 21] } }), (70,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 82, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 22] } }), (71,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
            dsts := [some 23, some 24], srcs := [PTX.Opnd.reg 76] } }), (72,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 83, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 23] } }), (73,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 84, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 24] } }), (74,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 118],
            srcs := [PTX.Opnd.reg 77, PTX.Opnd.reg 77, PTX.Opnd.reg 117] } }), (75,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 85],
            srcs := [PTX.Opnd.reg 77] } }), (76,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 119],
            srcs := [PTX.Opnd.reg 78, PTX.Opnd.reg 78, PTX.Opnd.reg 118] } }), (77,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 86],
            srcs := [PTX.Opnd.reg 78] } }), (78,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 120],
            srcs := [PTX.Opnd.reg 79, PTX.Opnd.reg 79, PTX.Opnd.reg 119] } }), (79,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 87],
            srcs := [PTX.Opnd.reg 79] } }), (80,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 121],
            srcs := [PTX.Opnd.reg 80, PTX.Opnd.reg 80, PTX.Opnd.reg 120] } }), (81,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 88],
            srcs := [PTX.Opnd.reg 80] } }), (82,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 122],
            srcs := [PTX.Opnd.reg 81, PTX.Opnd.reg 81, PTX.Opnd.reg 121] } }), (83,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 89],
            srcs := [PTX.Opnd.reg 81] } }), (84,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 123],
            srcs := [PTX.Opnd.reg 82, PTX.Opnd.reg 82, PTX.Opnd.reg 122] } }), (85,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 90],
            srcs := [PTX.Opnd.reg 82] } }), (86,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 124],
            srcs := [PTX.Opnd.reg 83, PTX.Opnd.reg 83, PTX.Opnd.reg 123] } }), (87,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 91],
            srcs := [PTX.Opnd.reg 83] } }), (88,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.fma, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rn), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 94],
            srcs := [PTX.Opnd.reg 84, PTX.Opnd.reg 84, PTX.Opnd.reg 124] } }), (89,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 92],
            srcs := [PTX.Opnd.reg 84] } })]
theorem path_entry_6_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_6 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [62, 63, 64, 65, 66, 67, 68, 69, 70, 71,
        72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89]) (by kernel_rfl)

abbrev pc_path_entry_7 : Nat := 92
def path_entry_7 : List (Nat × Instr) := [(92,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 95],
            srcs := [PTX.Opnd.imm 16] } }), (93,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 96],
            srcs := [PTX.Opnd.imm 31] } }), (94,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 97],
            srcs := [PTX.Opnd.imm (-1)] } })]
theorem path_entry_7_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_7 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [92, 93, 94]) (by kernel_rfl)

abbrev pc_path_entry_8 : Nat := 96
def path_entry_8 : List (Nat × Instr) := [(96,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := true, sat := false,
            relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
            dsts := [some 99], srcs := [PTX.Opnd.reg 94, PTX.Opnd.reg 93] } }), (97,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 100],
            srcs := [PTX.Opnd.imm 8] } })]
theorem path_entry_8_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_8 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [96, 97]) (by kernel_rfl)

abbrev pc_path_entry_9 : Nat := 99
def path_entry_9 : List (Nat × Instr) := [(99,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := true, sat := false,
            relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
            dsts := [some 102], srcs := [PTX.Opnd.reg 99, PTX.Opnd.reg 98] } }), (100,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 103],
            srcs := [PTX.Opnd.imm 4] } })]
theorem path_entry_9_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_9 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [99, 100]) (by kernel_rfl)

abbrev pc_path_entry_10 : Nat := 102
def path_entry_10 : List (Nat × Instr) := [(102,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := true, sat := false,
            relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
            dsts := [some 105], srcs := [PTX.Opnd.reg 102, PTX.Opnd.reg 101] } }), (103,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 106],
            srcs := [PTX.Opnd.imm 2] } })]
theorem path_entry_10_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_10 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [102, 103]) (by kernel_rfl)

abbrev pc_path_entry_11 : Nat := 105
def path_entry_11 : List (Nat × Instr) := [(105,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := true, sat := false,
            relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
            dsts := [some 108], srcs := [PTX.Opnd.reg 105, PTX.Opnd.reg 104] } }), (106,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 109],
            srcs := [PTX.Opnd.imm 1] } })]
theorem path_entry_11_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_11 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [105, 106]) (by kernel_rfl)

abbrev pc_path_entry_12 : Nat := 108
def path_entry_12 : List (Nat × Instr) := [(108,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := true, sat := false,
            relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
            dsts := [some 126], srcs := [PTX.Opnd.reg 108, PTX.Opnd.reg 107] } }), (109,
      { guard := some (3, false), op := PTX.Op.bra 111 false })]
theorem path_entry_12_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_12 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [108, 109]) (by kernel_rfl)

abbrev pc_path_entry_13 : Nat := 111
def path_entry_13 : List (Nat × Instr) := [(111,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.u) 32,
            sat := false, dsts := [some 4], srcs := [PTX.Opnd.reg 42, PTX.Opnd.imm 31] } }), (112,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 127],
            srcs := [PTX.Opnd.imm 0] } }), (113,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 128],
            srcs := [PTX.Opnd.imm 256] } })]
theorem path_entry_13_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_13 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [111, 112, 113]) (by kernel_rfl)

abbrev pc_path_entry_14 : Nat := 115
def path_entry_14 : List (Nat × Instr) :=
    [(115, { guard := some (4, false), op := PTX.Op.bra 147 false })]
theorem path_entry_14_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_14 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [115]) (by kernel_rfl)

abbrev pc_path_entry_15 : Nat := 116
def path_entry_15 : List (Nat × Instr) := [(116,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
            dsts := [some 129], srcs := [PTX.Opnd.reg 42, PTX.Opnd.imm 24] } }), (117,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
            sat := false, dsts := [some 5], srcs := [PTX.Opnd.reg 129, PTX.Opnd.imm 0] } }), (118,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 281],
            srcs := [PTX.Opnd.imm 0] } }), (119,
      { guard := some (5, false), op := PTX.Op.bra 125 false })]
theorem path_entry_15_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_15 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [116, 117, 118, 119]) (by kernel_rfl)

abbrev pc_path_entry_16 : Nat := 120
def path_entry_16 : List (Nat × Instr) := [(120,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
            dsts := [some 131], srcs := [PTX.Opnd.reg 44, PTX.Opnd.imm 2] } }), (121,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 132],
            srcs := [PTX.Opnd.sharedSym 0] } }), (122,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
            dsts := [some 133], srcs := [PTX.Opnd.reg 132, PTX.Opnd.reg 131] } }), (123,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
            dsts := [some 130], srcs := [PTX.Opnd.reg 133, PTX.Opnd.imm 16384] } })]
theorem path_entry_16_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_16 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [120, 121, 122, 123]) (by kernel_rfl)

abbrev pc_path_entry_17 : Nat := 125
def path_entry_17 : List (Nat × Instr) := [(125,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
            sat := false, dsts := [some 6], srcs := [PTX.Opnd.reg 44, PTX.Opnd.imm 0] } }), (126,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 135],
            srcs := [PTX.Opnd.imm 16] } }), (127,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 136],
            srcs := [PTX.Opnd.imm 31] } }), (128,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 137],
            srcs := [PTX.Opnd.imm (-1)] } })]
theorem path_entry_17_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_17 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [125, 126, 127, 128]) (by kernel_rfl)

abbrev pc_path_entry_18 : Nat := 130
def path_entry_18 : List (Nat × Instr) := [(130,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := true, sat := false,
            relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
            dsts := [some 139], srcs := [PTX.Opnd.reg 281, PTX.Opnd.reg 134] } }), (131,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 140],
            srcs := [PTX.Opnd.imm 8] } })]
theorem path_entry_18_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_18 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [130, 131]) (by kernel_rfl)

abbrev pc_path_entry_19 : Nat := 133
def path_entry_19 : List (Nat × Instr) := [(133,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := true, sat := false,
            relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
            dsts := [some 142], srcs := [PTX.Opnd.reg 139, PTX.Opnd.reg 138] } }), (134,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 143],
            srcs := [PTX.Opnd.imm 4] } })]
theorem path_entry_19_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_19 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [133, 134]) (by kernel_rfl)

abbrev pc_path_entry_20 : Nat := 136
def path_entry_20 : List (Nat × Instr) := [(136,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := true, sat := false,
            relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
            dsts := [some 145], srcs := [PTX.Opnd.reg 142, PTX.Opnd.reg 141] } }), (137,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 146],
            srcs := [PTX.Opnd.imm 2] } })]
theorem path_entry_20_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_20 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [136, 137]) (by kernel_rfl)

abbrev pc_path_entry_21 : Nat := 139
def path_entry_21 : List (Nat × Instr) := [(139,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := true, sat := false,
            relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
            dsts := [some 148], srcs := [PTX.Opnd.reg 145, PTX.Opnd.reg 144] } }), (140,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 149],
            srcs := [PTX.Opnd.imm 1] } })]
theorem path_entry_21_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_21 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [139, 140]) (by kernel_rfl)

abbrev pc_path_entry_22 : Nat := 142
def path_entry_22 : List (Nat × Instr) := [(142,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := true, sat := false,
            relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
            dsts := [some 151], srcs := [PTX.Opnd.reg 148, PTX.Opnd.reg 147] } }), (143,
      { guard := some (6, false), op := PTX.Op.bra 147 false })]
theorem path_entry_22_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_22 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [142, 143]) (by kernel_rfl)

abbrev pc_path_entry_23 : Nat := 144
def path_entry_23 : List (Nat × Instr) := [(144,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 152],
            srcs := [PTX.Opnd.sharedSym 0] } }), (145,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
            dsts := [some 150], srcs := [PTX.Opnd.reg 152, PTX.Opnd.imm 16384] } })]
theorem path_entry_23_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_23 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [144, 145]) (by kernel_rfl)

abbrev pc_path_entry_24 : Nat := 147
def path_entry_24 : List (Nat × Instr) := [(147,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 153],
            srcs := [PTX.Opnd.imm 0] } }), (148,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 154],
            srcs := [PTX.Opnd.imm 256] } })]
theorem path_entry_24_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_24 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [147, 148]) (by kernel_rfl)

abbrev pc_path_entry_25 : Nat := 150
def path_entry_25 : List (Nat × Instr) := [(150,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 274],
            srcs := [PTX.Opnd.sharedSym 0] } }), (151,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
            dsts := [some 156], srcs := [PTX.Opnd.reg 274, PTX.Opnd.imm 16384] } })]
theorem path_entry_25_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_25 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [150, 151]) (by kernel_rfl)

abbrev pc_path_entry_26 : Nat := 153
def path_entry_26 : List (Nat × Instr) := [(153,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 275],
            srcs := [PTX.Opnd.f32imm 1166016512] } }), (154,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.div, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
            relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
            dsts := [some 276], srcs := [PTX.Opnd.reg 155, PTX.Opnd.reg 275] } }), (155,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.add, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := none, mode := PTX.FMode.ieee, ftz := true, sat := false,
            relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
            dsts := [some 277], srcs := [PTX.Opnd.reg 276, PTX.Opnd.f32imm 897988541] } }), (156,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.rsqrt, ty := { fmt := PTX.FloatFmt.f32, lanes := 1 }, srcTys := [],
            cmpTy := none, rnd := none, mode := PTX.FMode.approx, ftz := true, sat := false,
            relu := false, oob := false, nanMod := false, xorsign := false, absMod := false,
            dsts := [some 278], srcs := [PTX.Opnd.reg 277] } }), (157,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 295],
            srcs := [PTX.Opnd.reg 278, PTX.Opnd.reg 278] } })]
theorem path_entry_26_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_26 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [153, 154, 155, 156, 157]) (by kernel_rfl)

abbrev pc_path_entry_27 : Nat := 161
def path_entry_27 : List (Nat × Instr) := [(161,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
            dsts := [some 25, some 26], srcs := [PTX.Opnd.reg 167] } }), (162,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 168, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 25] } }), (163,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 169, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 26] } }), (164,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
            dsts := [some 27, some 28], srcs := [PTX.Opnd.reg 170] } }), (165,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 171, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 27] } }), (166,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 172, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 28] } }), (167,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
            dsts := [some 29, some 30], srcs := [PTX.Opnd.reg 173] } }), (168,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 174, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 29] } }), (169,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 175, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 30] } }), (170,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
            dsts := [some 31, some 32], srcs := [PTX.Opnd.reg 176] } }), (171,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 177, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 31] } }), (172,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 178, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 32] } }), (173,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 292],
            srcs := [PTX.Opnd.reg 157, PTX.Opnd.reg 158] } }), (174,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rz), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 291],
            srcs := [PTX.Opnd.reg 292, PTX.Opnd.reg 295] } }), (175,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
            dsts := [some 180, some 182], srcs := [PTX.Opnd.reg 291] } }), (176,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 179],
            srcs := [PTX.Opnd.reg 180] } }), (177,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 181],
            srcs := [PTX.Opnd.reg 182] } }), (178,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 294],
            srcs := [PTX.Opnd.reg 159, PTX.Opnd.reg 160] } }), (179,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rz), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 293],
            srcs := [PTX.Opnd.reg 294, PTX.Opnd.reg 295] } }), (180,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
            dsts := [some 184, some 186], srcs := [PTX.Opnd.reg 293] } }), (181,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 183],
            srcs := [PTX.Opnd.reg 184] } }), (182,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 185],
            srcs := [PTX.Opnd.reg 186] } }), (183,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 297],
            srcs := [PTX.Opnd.reg 162, PTX.Opnd.reg 163] } }), (184,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rz), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 296],
            srcs := [PTX.Opnd.reg 297, PTX.Opnd.reg 295] } }), (185,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
            dsts := [some 188, some 190], srcs := [PTX.Opnd.reg 296] } }), (186,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 187],
            srcs := [PTX.Opnd.reg 188] } }), (187,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 189],
            srcs := [PTX.Opnd.reg 190] } }), (188,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 299],
            srcs := [PTX.Opnd.reg 164, PTX.Opnd.reg 165] } }), (189,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rz), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 298],
            srcs := [PTX.Opnd.reg 299, PTX.Opnd.reg 295] } }), (190,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
            dsts := [some 192, some 194], srcs := [PTX.Opnd.reg 298] } }), (191,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 191],
            srcs := [PTX.Opnd.reg 192] } }), (192,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 193],
            srcs := [PTX.Opnd.reg 194] } }), (193,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 301],
            srcs := [PTX.Opnd.reg 179, PTX.Opnd.reg 181] } }), (194,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 302],
            srcs := [PTX.Opnd.reg 168, PTX.Opnd.reg 169] } }), (195,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rz), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 300],
            srcs := [PTX.Opnd.reg 301, PTX.Opnd.reg 302] } }), (196,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
            dsts := [some 195, some 196], srcs := [PTX.Opnd.reg 300] } }), (197,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 204],
            srcs := [PTX.Opnd.reg 195] } }), (198,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 203],
            srcs := [PTX.Opnd.reg 196] } }), (199,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 304],
            srcs := [PTX.Opnd.reg 183, PTX.Opnd.reg 185] } }), (200,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 305],
            srcs := [PTX.Opnd.reg 171, PTX.Opnd.reg 172] } }), (201,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rz), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 303],
            srcs := [PTX.Opnd.reg 304, PTX.Opnd.reg 305] } }), (202,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
            dsts := [some 197, some 198], srcs := [PTX.Opnd.reg 303] } }), (203,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 206],
            srcs := [PTX.Opnd.reg 197] } }), (204,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 205],
            srcs := [PTX.Opnd.reg 198] } }), (205,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 307],
            srcs := [PTX.Opnd.reg 187, PTX.Opnd.reg 189] } }), (206,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 308],
            srcs := [PTX.Opnd.reg 174, PTX.Opnd.reg 175] } }), (207,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rz), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 306],
            srcs := [PTX.Opnd.reg 307, PTX.Opnd.reg 308] } }), (208,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
            dsts := [some 199, some 200], srcs := [PTX.Opnd.reg 306] } }), (209,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 208],
            srcs := [PTX.Opnd.reg 199] } }), (210,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 207],
            srcs := [PTX.Opnd.reg 200] } }), (211,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 310],
            srcs := [PTX.Opnd.reg 191, PTX.Opnd.reg 193] } }), (212,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 311],
            srcs := [PTX.Opnd.reg 177, PTX.Opnd.reg 178] } }), (213,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rz), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 309],
            srcs := [PTX.Opnd.reg 310, PTX.Opnd.reg 311] } }), (214,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
            dsts := [some 201, some 202], srcs := [PTX.Opnd.reg 309] } }), (215,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 210],
            srcs := [PTX.Opnd.reg 201] } }), (216,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 209],
            srcs := [PTX.Opnd.reg 202] } }), (217,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
            src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
            sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
            pack := false, d := 211, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 203, PTX.Opnd.reg 204] } }), (218,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
            src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
            sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
            pack := false, d := 212, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 205, PTX.Opnd.reg 206] } }), (219,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
            src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
            sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
            pack := false, d := 213, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 207, PTX.Opnd.reg 208] } }), (220,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.packed (PTX.DType.float (PTX.FType.f16)) 2,
            src := PTX.DType.float (PTX.FType.f32), rnd := some (PTX.CvtRnd.rn), ftz := false,
            sat := false, relu := false, satfinite := false, pzo := false, scaled := false,
            pack := false, d := 214, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 209, PTX.Opnd.reg 210] } }), (221,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
            dsts := [some 312], srcs := [PTX.Opnd.reg 284, PTX.Opnd.reg 289] } })]
theorem path_entry_27_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_27 :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [161, 162, 163, 164, 165, 166, 167, 168,
        169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186,
        187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204,
        205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221])
      (by kernel_rfl)

abbrev pc_path_entry_28a : Nat := 226
def path_entry_28a : List (Nat × Instr) := [(226,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
            dsts := [some 33, some 34], srcs := [PTX.Opnd.reg 225] } }), (227,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 226, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 33] } }), (228,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 227, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 34] } }), (229,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
            dsts := [some 35, some 36], srcs := [PTX.Opnd.reg 228] } }), (230,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 229, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 35] } }), (231,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 230, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 36] } }), (232,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
            dsts := [some 37, some 38], srcs := [PTX.Opnd.reg 231] } }), (233,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 232, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 37] } }), (234,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 233, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 38] } }), (235,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 32,
            dsts := [some 39, some 40], srcs := [PTX.Opnd.reg 234] } }), (236,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 235, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 39] } }), (237,
      { guard := none,
        op := PTX.Op.cvt
          { dst := PTX.DType.float (PTX.FType.f32), src := PTX.DType.float (PTX.FType.f16),
            rnd := none, ftz := false, sat := false, relu := false, satfinite := false,
            pzo := false, scaled := false, pack := false, d := 236, ext := PTX.MemExt.same,
            srcs := [PTX.Opnd.reg 40] } }), (238,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 315],
            srcs := [PTX.Opnd.reg 215, PTX.Opnd.reg 216] } }), (239,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rz), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 314],
            srcs := [PTX.Opnd.reg 315, PTX.Opnd.reg 295] } }), (240,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
            dsts := [some 238, some 240], srcs := [PTX.Opnd.reg 314] } }), (241,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 237],
            srcs := [PTX.Opnd.reg 238] } }), (242,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 239],
            srcs := [PTX.Opnd.reg 240] } }), (243,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 317],
            srcs := [PTX.Opnd.reg 217, PTX.Opnd.reg 218] } }), (244,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rz), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 316],
            srcs := [PTX.Opnd.reg 317, PTX.Opnd.reg 295] } }), (245,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
            dsts := [some 242, some 244], srcs := [PTX.Opnd.reg 316] } }), (246,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 241],
            srcs := [PTX.Opnd.reg 242] } }), (247,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 243],
            srcs := [PTX.Opnd.reg 244] } }), (248,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 319],
            srcs := [PTX.Opnd.reg 220, PTX.Opnd.reg 221] } }), (249,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rz), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 318],
            srcs := [PTX.Opnd.reg 319, PTX.Opnd.reg 295] } }), (250,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
            dsts := [some 246, some 248], srcs := [PTX.Opnd.reg 318] } }), (251,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 245],
            srcs := [PTX.Opnd.reg 246] } }), (252,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 247],
            srcs := [PTX.Opnd.reg 248] } }), (253,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 321],
            srcs := [PTX.Opnd.reg 222, PTX.Opnd.reg 223] } }), (254,
      { guard := none,
        op := PTX.Op.float
          { op := PTX.FOp.mul, ty := { fmt := PTX.FloatFmt.f32, lanes := 2 }, srcTys := [],
            cmpTy := none, rnd := some (PTX.FloatRound.rz), mode := PTX.FMode.ieee, ftz := true,
            sat := false, relu := false, oob := false, nanMod := false, xorsign := false,
            absMod := false, dsts := [some 320],
            srcs := [PTX.Opnd.reg 321, PTX.Opnd.reg 295] } }), (255,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
            dsts := [some 250, some 252], srcs := [PTX.Opnd.reg 320] } })]
theorem path_entry_28a_ok : checkCodeTable PTX.Kernels.RmsNorm.Decoded.kernel path_entry_28a :=
  checkCodeTable_of_slice_extractAt shardCode_ok (pcs := [226, 227, 228, 229, 230, 231, 232, 233,
        234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251,
        252, 253, 254, 255]) (by kernel_rfl)

end PTX.Kernels.RmsNorm.Proof.Cert

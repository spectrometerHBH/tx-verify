-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Data.Decoded

@[expose] public section

/-! Generated instruction data for the Paths6 certificate. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Cert.Paths6
open PTX

def path_entry_919 : List (Nat × Instr) := [(8447,
      { guard := none,
        op := PTX.Op.mem
          { kind := PTX.MemKind.load, space := some (PTX.StateSpace.param), sem := PTX.Sem.weak,
            scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
            nc := false, noftz := false,
            hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
            addr :=
              { base := PTX.AddrBase.param
                  "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_ob\
                  ject_at__tensor000o111012_tensorptrbf16gmemalign16oi64div81i64div8i64div8_tensorp\
                  trbf16gmemalign16o1i64div8_0_param_12" false, off := 0 }, dsts := [some 7134],
            srcs := [], mmio := false } }), (8448,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
            sat := false, dsts := [some 736], srcs := [PTX.Opnd.reg 1632, PTX.Opnd.imm 0] } }), (
      8449,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
            dsts := [some 6500],
            srcs := [PTX.Opnd.imm 16, PTX.Opnd.imm (-16), PTX.Opnd.reg 736] } }), (8450,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
            dsts := [some 6501], srcs := [PTX.Opnd.reg 1612, PTX.Opnd.imm 2] } }), (8451,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
            sat := false, dsts := [some 737], srcs := [PTX.Opnd.reg 6501, PTX.Opnd.imm 0] } }), (
      8452,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
            dsts := [some 6502],
            srcs := [PTX.Opnd.imm 32, PTX.Opnd.imm (-32), PTX.Opnd.reg 737] } }), (8453,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
            dsts := [some 6503], srcs := [PTX.Opnd.reg 1612, PTX.Opnd.imm 4] } }), (8454,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
            sat := false, dsts := [some 738], srcs := [PTX.Opnd.reg 6503, PTX.Opnd.imm 0] } }), (
      8455,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
            dsts := [some 6504],
            srcs := [PTX.Opnd.imm 64, PTX.Opnd.imm (-64), PTX.Opnd.reg 738] } }), (8456,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
            dsts := [some 6505], srcs := [PTX.Opnd.reg 1630, PTX.Opnd.imm 68608] } }), (8457,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
            dsts := [some 6506], srcs := [PTX.Opnd.reg 6505, PTX.Opnd.imm 3] } }), (8458,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
            dsts := [some 6507], srcs := [PTX.Opnd.reg 6506, PTX.Opnd.imm 112] } }), (8459,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
            dsts := [some 6508], srcs := [PTX.Opnd.reg 6507, PTX.Opnd.reg 6505] } }), (8460,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
            dsts := [some 6509], srcs := [PTX.Opnd.reg 1631, PTX.Opnd.imm 3] } }), (8461,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
            dsts := [some 6510], srcs := [PTX.Opnd.reg 6509, PTX.Opnd.imm 112] } }), (8462,
      { guard := none,
        op := PTX.Op.int
          { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
            dsts := [some 6511], srcs := [PTX.Opnd.reg 6510, PTX.Opnd.reg 1631] } }), (8463,
      { guard := none,
        op := PTX.Op.move
          { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 6498],
            srcs := [PTX.Opnd.imm 1] } })]

end PTX.Kernels.TmlFa4Fwd.Proof.Cert.Paths6

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Cert.Shard4

@[expose] public section

set_option linter.style.longLine false

namespace PTX.Kernels.TmlFa4Fwd.Flow
open PTX PTX.V5.Cert PTX.Kernels.TmlFa4Fwd.Proof.Shard4

theorem code_2048 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2048]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mad (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2499],
          srcs := [PTX.Opnd.reg 7197, PTX.Opnd.reg 7139, PTX.Opnd.reg 1186] } } :=
  codeSlice_at shardCode_ok (i := 0) rfl

theorem code_2049 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2049]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.le) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 362],
          srcs := [PTX.Opnd.reg 2499, PTX.Opnd.reg 1072] } } :=
  codeSlice_at shardCode_ok (i := 1) rfl

theorem code_2050 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2050]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.vote (PTX.VoteMode.ballot) false,
          ty := some (PTX.DType.int (PTX.IType.b) 32), dsts := [some 2500],
          srcs := [PTX.Opnd.reg 362], mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 2) rfl

theorem code_2051 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2051]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.popc, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1187], srcs := [PTX.Opnd.reg 2500] } } :=
  codeSlice_at shardCode_ok (i := 3) rfl

theorem code_2052 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2052]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7203], srcs := [PTX.Opnd.reg 1187, PTX.Opnd.reg 7199] } } :=
  codeSlice_at shardCode_ok (i := 4) rfl

theorem code_2053 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2053]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 363], srcs := [PTX.Opnd.reg 2500, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 5) rfl

theorem code_2054 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2054]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7201],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 6) rfl

theorem code_2055 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2055]? = some
    { guard := some (363, false), op := PTX.Op.bra 2059 false } :=
  codeSlice_at shardCode_ok (i := 7) rfl

theorem code_2056 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2056]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2501], srcs := [PTX.Opnd.reg 1187, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 8) rfl

theorem code_2057 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2057]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2502], srcs := [PTX.Opnd.reg 7197, PTX.Opnd.reg 2501, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 9) rfl

theorem code_2058 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2058]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7201], srcs := [PTX.Opnd.reg 2502, PTX.Opnd.reg 7139] } } :=
  codeSlice_at shardCode_ok (i := 10) rfl

theorem code_2059 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2059]? = some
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
                16gmemalign16o1i64div8_0_param_22" false, off := 0 }, dsts := [some 7156],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 11) rfl

theorem code_2060 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2060]? = some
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
                16gmemalign16o1i64div8_0_param_19" false, off := 0 }, dsts := [some 7148],
          srcs := [], mmio := false } } :=
  codeSlice_at shardCode_ok (i := 12) rfl

theorem code_2061 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2061]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2503], srcs := [PTX.Opnd.reg 7196, PTX.Opnd.reg 1187, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 13) rfl

theorem code_2062 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2062]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2504], srcs := [PTX.Opnd.reg 1186, PTX.Opnd.reg 7201] } } :=
  codeSlice_at shardCode_ok (i := 14) rfl

theorem code_2063 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2063]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2505], srcs := [PTX.Opnd.reg 1072, PTX.Opnd.reg 2504] } } :=
  codeSlice_at shardCode_ok (i := 15) rfl

theorem code_2064 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2064]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2506], srcs := [PTX.Opnd.reg 2503, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 16) rfl

theorem code_2065 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2065]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2507], srcs := [PTX.Opnd.reg 2506, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 17) rfl

theorem code_2066 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2066]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 364],
          srcs := [PTX.Opnd.reg 2507, PTX.Opnd.reg 7156] } } :=
  codeSlice_at shardCode_ok (i := 18) rfl

theorem code_2067 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2067]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2508], srcs := [PTX.Opnd.reg 2506, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 19) rfl

theorem code_2068 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2068]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 365],
          srcs := [PTX.Opnd.reg 2508, PTX.Opnd.reg 7156] } } :=
  codeSlice_at shardCode_ok (i := 20) rfl

theorem code_2069 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2069]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2509], srcs := [PTX.Opnd.reg 2506, PTX.Opnd.imm 5] } } :=
  codeSlice_at shardCode_ok (i := 21) rfl

theorem code_2070 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2070]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 366],
          srcs := [PTX.Opnd.reg 2509, PTX.Opnd.reg 7156] } } :=
  codeSlice_at shardCode_ok (i := 22) rfl

theorem code_2071 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2071]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2510], srcs := [PTX.Opnd.reg 2506, PTX.Opnd.imm 6] } } :=
  codeSlice_at shardCode_ok (i := 23) rfl

theorem code_2072 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2072]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 367],
          srcs := [PTX.Opnd.reg 2510, PTX.Opnd.reg 7156] } } :=
  codeSlice_at shardCode_ok (i := 24) rfl

theorem code_2073 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2073]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2511],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 2, PTX.Opnd.reg 367] } } :=
  codeSlice_at shardCode_ok (i := 25) rfl

theorem code_2074 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2074]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2512],
          srcs := [PTX.Opnd.reg 2511, PTX.Opnd.imm 4, PTX.Opnd.reg 366] } } :=
  codeSlice_at shardCode_ok (i := 26) rfl

theorem code_2075 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2075]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2513],
          srcs := [PTX.Opnd.reg 2512, PTX.Opnd.imm 8, PTX.Opnd.reg 365] } } :=
  codeSlice_at shardCode_ok (i := 27) rfl

theorem code_2076 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2076]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2514],
          srcs := [PTX.Opnd.reg 2513, PTX.Opnd.imm 16, PTX.Opnd.reg 364] } } :=
  codeSlice_at shardCode_ok (i := 28) rfl

theorem code_2077 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2077]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.min false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2515], srcs := [PTX.Opnd.reg 2514, PTX.Opnd.reg 7139] } } :=
  codeSlice_at shardCode_ok (i := 29) rfl

theorem code_2078 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2078]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2516], srcs := [PTX.Opnd.reg 2515, PTX.Opnd.reg 2503] } } :=
  codeSlice_at shardCode_ok (i := 30) rfl

theorem code_2079 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2079]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.div, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2517], srcs := [PTX.Opnd.reg 2505, PTX.Opnd.reg 2516] } } :=
  codeSlice_at shardCode_ok (i := 31) rfl

theorem code_2080 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2080]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2518], srcs := [PTX.Opnd.reg 2516, PTX.Opnd.reg 2517] } } :=
  codeSlice_at shardCode_ok (i := 32) rfl

theorem code_2081 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2081]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 368],
          srcs := [PTX.Opnd.reg 2505, PTX.Opnd.reg 2518] } } :=
  codeSlice_at shardCode_ok (i := 33) rfl

theorem code_2082 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2082]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2519], srcs := [PTX.Opnd.reg 2516, PTX.Opnd.reg 2505] } } :=
  codeSlice_at shardCode_ok (i := 34) rfl

theorem code_2083 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2083]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 369], srcs := [PTX.Opnd.reg 2519, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 35) rfl

theorem code_2084 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2084]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 370],
          srcs := [PTX.Opnd.reg 368, PTX.Opnd.reg 369] } } :=
  codeSlice_at shardCode_ok (i := 36) rfl

theorem code_2085 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2085]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2520],
          srcs := [PTX.Opnd.imm (-1), PTX.Opnd.imm 0, PTX.Opnd.reg 370] } } :=
  codeSlice_at shardCode_ok (i := 37) rfl

theorem code_2086 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2086]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2521], srcs := [PTX.Opnd.reg 2517, PTX.Opnd.reg 2520] } } :=
  codeSlice_at shardCode_ok (i := 38) rfl

theorem code_2087 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2087]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2522], srcs := [PTX.Opnd.reg 2521, PTX.Opnd.reg 2516] } } :=
  codeSlice_at shardCode_ok (i := 39) rfl

theorem code_2088 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2088]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2523], srcs := [PTX.Opnd.reg 2505, PTX.Opnd.reg 2522] } } :=
  codeSlice_at shardCode_ok (i := 40) rfl

theorem code_2089 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2089]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2524], srcs := [PTX.Opnd.reg 2521, PTX.Opnd.reg 2515] } } :=
  codeSlice_at shardCode_ok (i := 41) rfl

theorem code_2090 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2090]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2525], srcs := [PTX.Opnd.reg 2524, PTX.Opnd.reg 2515] } } :=
  codeSlice_at shardCode_ok (i := 42) rfl

theorem code_2091 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2091]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 371],
          srcs := [PTX.Opnd.reg 2525, PTX.Opnd.reg 7139] } } :=
  codeSlice_at shardCode_ok (i := 43) rfl

theorem code_2092 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2092]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2526], srcs := [PTX.Opnd.reg 7139, PTX.Opnd.reg 2524] } } :=
  codeSlice_at shardCode_ok (i := 44) rfl

theorem code_2093 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2093]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2527],
          srcs := [PTX.Opnd.reg 2526, PTX.Opnd.reg 2515, PTX.Opnd.reg 371] } } :=
  codeSlice_at shardCode_ok (i := 45) rfl

theorem code_2094 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2094]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.div, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2528], srcs := [PTX.Opnd.reg 2523, PTX.Opnd.reg 2527] } } :=
  codeSlice_at shardCode_ok (i := 46) rfl

theorem code_2095 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2095]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.lo), ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2529], srcs := [PTX.Opnd.reg 2527, PTX.Opnd.reg 2528] } } :=
  codeSlice_at shardCode_ok (i := 47) rfl

theorem code_2096 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2096]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2530], srcs := [PTX.Opnd.reg 2527, PTX.Opnd.reg 2523] } } :=
  codeSlice_at shardCode_ok (i := 48) rfl

theorem code_2097 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2097]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 372],
          srcs := [PTX.Opnd.reg 2523, PTX.Opnd.reg 2529] } } :=
  codeSlice_at shardCode_ok (i := 49) rfl

theorem code_2098 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2098]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 373],
          srcs := [PTX.Opnd.reg 2530, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 50) rfl

theorem code_2099 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2099]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.pred, sat := false, dsts := [some 374],
          srcs := [PTX.Opnd.reg 372, PTX.Opnd.reg 373] } } :=
  codeSlice_at shardCode_ok (i := 51) rfl

theorem code_2100 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2100]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2531],
          srcs := [PTX.Opnd.imm (-1), PTX.Opnd.imm 0, PTX.Opnd.reg 374] } } :=
  codeSlice_at shardCode_ok (i := 52) rfl

theorem code_2101 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2101]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2532], srcs := [PTX.Opnd.reg 2503, PTX.Opnd.reg 2528] } } :=
  codeSlice_at shardCode_ok (i := 53) rfl

theorem code_2102 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2102]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2533], srcs := [PTX.Opnd.reg 2532, PTX.Opnd.reg 2531] } } :=
  codeSlice_at shardCode_ok (i := 54) rfl

theorem code_2103 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2103]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 781],
          srcs := [PTX.Opnd.reg 7203, PTX.Opnd.reg 7148] } } :=
  codeSlice_at shardCode_ok (i := 55) rfl

theorem code_2104 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2104]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2534], srcs := [PTX.Opnd.reg 2533, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 56) rfl

theorem code_2105 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2105]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7202], srcs := [PTX.Opnd.reg 2534, PTX.Opnd.imm 256] } } :=
  codeSlice_at shardCode_ok (i := 57) rfl

theorem code_2106 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2106]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2562], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 8] } } :=
  codeSlice_at shardCode_ok (i := 58) rfl

theorem code_2107 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2107]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 375],
          srcs := [PTX.Opnd.reg 781] } } :=
  codeSlice_at shardCode_ok (i := 59) rfl

theorem code_2108 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2108]? = some
    { guard := some (375, false), op := PTX.Op.bra 2763 false } :=
  codeSlice_at shardCode_ok (i := 60) rfl

theorem code_2109 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2109]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1188], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 80] } } :=
  codeSlice_at shardCode_ok (i := 61) rfl

theorem code_2110 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2110]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.mul (PTX.MulMode.wide), ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 7880], srcs := [PTX.Opnd.reg 7203, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 62) rfl

theorem code_2111 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2111]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7881], srcs := [PTX.Opnd.reg 7502, PTX.Opnd.reg 7880] } } :=
  codeSlice_at shardCode_ok (i := 63) rfl

theorem code_2112 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2112]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7881 64, off := 0 }, dsts := [some 2538], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 64) rfl

theorem code_2113 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2113]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7881 64, off := 4 }, dsts := [some 2539], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 65) rfl

theorem code_2114 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2114]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.sub, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2540], srcs := [PTX.Opnd.reg 2538, PTX.Opnd.reg 2539] } } :=
  codeSlice_at shardCode_ok (i := 66) rfl

theorem code_2115 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2115]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 64, sat := false,
          dsts := [some 7882], srcs := [PTX.Opnd.reg 7503, PTX.Opnd.reg 7880] } } :=
  codeSlice_at shardCode_ok (i := 67) rfl

theorem code_2116 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2116]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7882 64, off := 0 }, dsts := [some 2541], srcs := [],
          mmio := false } } :=
  codeSlice_at shardCode_ok (i := 68) rfl

theorem code_2117 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2117]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2542], srcs := [PTX.Opnd.reg 2541, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 69) rfl

theorem code_2118 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2118]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 2543], srcs := [PTX.Opnd.reg 2542, PTX.Opnd.imm 25] } } :=
  codeSlice_at shardCode_ok (i := 70) rfl

theorem code_2119 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2119]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2544], srcs := [PTX.Opnd.reg 2541, PTX.Opnd.reg 2543] } } :=
  codeSlice_at shardCode_ok (i := 71) rfl

theorem code_2120 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2120]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2545], srcs := [PTX.Opnd.reg 2544, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 72) rfl

theorem code_2121 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2121]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2546], srcs := [PTX.Opnd.reg 2544, PTX.Opnd.imm (-128)] } } :=
  codeSlice_at shardCode_ok (i := 73) rfl

theorem code_2122 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2122]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 376],
          srcs := [PTX.Opnd.reg 2541, PTX.Opnd.reg 2546] } } :=
  codeSlice_at shardCode_ok (i := 74) rfl

theorem code_2123 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2123]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 377],
          srcs := [PTX.Opnd.reg 2541, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 75) rfl

theorem code_2124 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2124]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 378],
          srcs := [PTX.Opnd.reg 377, PTX.Opnd.reg 376] } } :=
  codeSlice_at shardCode_ok (i := 76) rfl

theorem code_2125 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2125]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2547],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 378] } } :=
  codeSlice_at shardCode_ok (i := 77) rfl

theorem code_2126 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2126]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2548], srcs := [PTX.Opnd.reg 2545, PTX.Opnd.reg 2547] } } :=
  codeSlice_at shardCode_ok (i := 78) rfl

theorem code_2127 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2127]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2549], srcs := [PTX.Opnd.reg 2541, PTX.Opnd.reg 7202] } } :=
  codeSlice_at shardCode_ok (i := 79) rfl

theorem code_2128 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2128]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2550], srcs := [PTX.Opnd.reg 2549, PTX.Opnd.reg 2540] } } :=
  codeSlice_at shardCode_ok (i := 80) rfl

theorem code_2129 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2129]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2551], srcs := [PTX.Opnd.reg 2550, PTX.Opnd.imm 31] } } :=
  codeSlice_at shardCode_ok (i := 81) rfl

theorem code_2130 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2130]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 2552], srcs := [PTX.Opnd.reg 2551, PTX.Opnd.imm 25] } } :=
  codeSlice_at shardCode_ok (i := 82) rfl

theorem code_2131 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2131]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2553], srcs := [PTX.Opnd.reg 2550, PTX.Opnd.reg 2552] } } :=
  codeSlice_at shardCode_ok (i := 83) rfl

theorem code_2132 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2132]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2554], srcs := [PTX.Opnd.reg 2553, PTX.Opnd.imm 7] } } :=
  codeSlice_at shardCode_ok (i := 84) rfl

theorem code_2133 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2133]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2555], srcs := [PTX.Opnd.reg 2553, PTX.Opnd.imm (-128)] } } :=
  codeSlice_at shardCode_ok (i := 85) rfl

theorem code_2134 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2134]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 379],
          srcs := [PTX.Opnd.reg 2550, PTX.Opnd.reg 2555] } } :=
  codeSlice_at shardCode_ok (i := 86) rfl

theorem code_2135 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2135]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.gt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 380],
          srcs := [PTX.Opnd.reg 2550, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 87) rfl

theorem code_2136 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2136]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.pred, sat := false, dsts := [some 381],
          srcs := [PTX.Opnd.reg 380, PTX.Opnd.reg 379] } } :=
  codeSlice_at shardCode_ok (i := 88) rfl

theorem code_2137 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2137]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2556],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 381] } } :=
  codeSlice_at shardCode_ok (i := 89) rfl

theorem code_2138 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2138]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2557], srcs := [PTX.Opnd.reg 2554, PTX.Opnd.reg 2556] } } :=
  codeSlice_at shardCode_ok (i := 90) rfl

theorem code_2139 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2139]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.min false, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1189], srcs := [PTX.Opnd.reg 2548, PTX.Opnd.reg 2557] } } :=
  codeSlice_at shardCode_ok (i := 91) rfl

theorem code_2140 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2140]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2536],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 92) rfl

theorem code_2141 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2141]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9634 2535 0 (PTX.Opnd.reg 2536) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 93) rfl

theorem code_2142 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2142]? = some
    { guard := some (9634, false), op := PTX.Op.bra 2144 true } :=
  codeSlice_at shardCode_ok (i := 94) rfl

theorem code_2143 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2143]? = some
    { guard := none, op := PTX.Op.bra 2141 true } :=
  codeSlice_at shardCode_ok (i := 95) rfl

theorem code_2144 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2144]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2537], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 96) rfl

theorem code_2145 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2145]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9635 2537 0 (PTX.Opnd.reg 2536) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 97) rfl

theorem code_2146 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2146]? = some
    { guard := some (9635, false), op := PTX.Op.bra 2148 true } :=
  codeSlice_at shardCode_ok (i := 98) rfl

theorem code_2147 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2147]? = some
    { guard := none, op := PTX.Op.bra 2145 true } :=
  codeSlice_at shardCode_ok (i := 99) rfl

theorem code_2148 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2148]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 2558], srcs := [PTX.Opnd.reg 1178, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 100) rfl

theorem code_2149 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2149]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2559], srcs := [PTX.Opnd.reg 2558, PTX.Opnd.imm 16320] } } :=
  codeSlice_at shardCode_ok (i := 101) rfl

theorem code_2150 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2150]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2560], srcs := [PTX.Opnd.reg 2559, PTX.Opnd.imm 65536] } } :=
  codeSlice_at shardCode_ok (i := 102) rfl

theorem code_2151 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2151]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2564], srcs := [PTX.Opnd.reg 2560, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 103) rfl

theorem code_2152 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2152]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2574], srcs := [PTX.Opnd.reg 2536, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 104) rfl

theorem code_2153 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2153]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [none, some 9636], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 105) rfl

theorem code_2154 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2154]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9638],
          srcs := [PTX.Opnd.reg 2574] } } :=
  codeSlice_at shardCode_ok (i := 106) rfl

theorem code_2155 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2155]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9639],
          srcs := [PTX.Opnd.reg 2564] } } :=
  codeSlice_at shardCode_ok (i := 107) rfl

theorem code_2156 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2156]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9643],
          srcs := [PTX.Opnd.imm 1073758272] } } :=
  codeSlice_at shardCode_ok (i := 108) rfl

theorem code_2157 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2157]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9640, some 9642], srcs := [PTX.Opnd.reg 9624] } } :=
  codeSlice_at shardCode_ok (i := 109) rfl

theorem code_2158 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2158]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9640], srcs := [PTX.Opnd.reg 9640, PTX.Opnd.imm (-2048)] } } :=
  codeSlice_at shardCode_ok (i := 110) rfl

theorem code_2159 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2159]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9624],
          srcs := [PTX.Opnd.reg 9640, PTX.Opnd.reg 9642] } } :=
  codeSlice_at shardCode_ok (i := 111) rfl

theorem code_2160 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2160]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9644],
          srcs := [PTX.Opnd.reg 9639, PTX.Opnd.reg 9643] } } :=
  codeSlice_at shardCode_ok (i := 112) rfl

theorem code_2161 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2161]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9640, some 9642], srcs := [PTX.Opnd.reg 9625] } } :=
  codeSlice_at shardCode_ok (i := 113) rfl

theorem code_2162 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2162]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9640], srcs := [PTX.Opnd.reg 9640, PTX.Opnd.imm (-2048)] } } :=
  codeSlice_at shardCode_ok (i := 114) rfl

theorem code_2163 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2163]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9641], srcs := [PTX.Opnd.reg 9639, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 115) rfl

theorem code_2164 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2164]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9625],
          srcs := [PTX.Opnd.reg 9640, PTX.Opnd.reg 9642] } } :=
  codeSlice_at shardCode_ok (i := 116) rfl

theorem code_2165 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2165]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9645],
          srcs := [PTX.Opnd.reg 9641, PTX.Opnd.reg 9643] } } :=
  codeSlice_at shardCode_ok (i := 117) rfl

theorem code_2166 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2166]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9640, some 9642], srcs := [PTX.Opnd.reg 9626] } } :=
  codeSlice_at shardCode_ok (i := 118) rfl

theorem code_2167 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2167]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9640], srcs := [PTX.Opnd.reg 9640, PTX.Opnd.imm (-2048)] } } :=
  codeSlice_at shardCode_ok (i := 119) rfl

theorem code_2168 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2168]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9641], srcs := [PTX.Opnd.reg 9639, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 120) rfl

theorem code_2169 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2169]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9626],
          srcs := [PTX.Opnd.reg 9640, PTX.Opnd.reg 9642] } } :=
  codeSlice_at shardCode_ok (i := 121) rfl

theorem code_2170 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2170]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9646],
          srcs := [PTX.Opnd.reg 9641, PTX.Opnd.reg 9643] } } :=
  codeSlice_at shardCode_ok (i := 122) rfl

theorem code_2171 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2171]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9640, some 9642], srcs := [PTX.Opnd.reg 9627] } } :=
  codeSlice_at shardCode_ok (i := 123) rfl

theorem code_2172 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2172]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9640], srcs := [PTX.Opnd.reg 9640, PTX.Opnd.imm (-2048)] } } :=
  codeSlice_at shardCode_ok (i := 124) rfl

theorem code_2173 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2173]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9641], srcs := [PTX.Opnd.reg 9639, PTX.Opnd.imm 6] } } :=
  codeSlice_at shardCode_ok (i := 125) rfl

theorem code_2174 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2174]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9627],
          srcs := [PTX.Opnd.reg 9640, PTX.Opnd.reg 9642] } } :=
  codeSlice_at shardCode_ok (i := 126) rfl

theorem code_2175 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2175]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9647],
          srcs := [PTX.Opnd.reg 9641, PTX.Opnd.reg 9643] } } :=
  codeSlice_at shardCode_ok (i := 127) rfl

theorem code_2176 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2176]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9640, some 9642], srcs := [PTX.Opnd.reg 9628] } } :=
  codeSlice_at shardCode_ok (i := 128) rfl

theorem code_2177 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2177]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9640], srcs := [PTX.Opnd.reg 9640, PTX.Opnd.imm (-2048)] } } :=
  codeSlice_at shardCode_ok (i := 129) rfl

theorem code_2178 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2178]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9641], srcs := [PTX.Opnd.reg 9639, PTX.Opnd.imm 1024] } } :=
  codeSlice_at shardCode_ok (i := 130) rfl

theorem code_2179 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2179]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9628],
          srcs := [PTX.Opnd.reg 9640, PTX.Opnd.reg 9642] } } :=
  codeSlice_at shardCode_ok (i := 131) rfl

theorem code_2180 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2180]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9648],
          srcs := [PTX.Opnd.reg 9641, PTX.Opnd.reg 9643] } } :=
  codeSlice_at shardCode_ok (i := 132) rfl

theorem code_2181 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2181]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9640, some 9642], srcs := [PTX.Opnd.reg 9629] } } :=
  codeSlice_at shardCode_ok (i := 133) rfl

theorem code_2182 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2182]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9640], srcs := [PTX.Opnd.reg 9640, PTX.Opnd.imm (-2048)] } } :=
  codeSlice_at shardCode_ok (i := 134) rfl

theorem code_2183 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2183]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9641], srcs := [PTX.Opnd.reg 9639, PTX.Opnd.imm 1026] } } :=
  codeSlice_at shardCode_ok (i := 135) rfl

theorem code_2184 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2184]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9629],
          srcs := [PTX.Opnd.reg 9640, PTX.Opnd.reg 9642] } } :=
  codeSlice_at shardCode_ok (i := 136) rfl

theorem code_2185 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2185]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9649],
          srcs := [PTX.Opnd.reg 9641, PTX.Opnd.reg 9643] } } :=
  codeSlice_at shardCode_ok (i := 137) rfl

theorem code_2186 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2186]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9640, some 9642], srcs := [PTX.Opnd.reg 9630] } } :=
  codeSlice_at shardCode_ok (i := 138) rfl

theorem code_2187 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2187]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9640], srcs := [PTX.Opnd.reg 9640, PTX.Opnd.imm (-2048)] } } :=
  codeSlice_at shardCode_ok (i := 139) rfl

theorem code_2188 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2188]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9641], srcs := [PTX.Opnd.reg 9639, PTX.Opnd.imm 1028] } } :=
  codeSlice_at shardCode_ok (i := 140) rfl

theorem code_2189 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2189]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9630],
          srcs := [PTX.Opnd.reg 9640, PTX.Opnd.reg 9642] } } :=
  codeSlice_at shardCode_ok (i := 141) rfl

theorem code_2190 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2190]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9650],
          srcs := [PTX.Opnd.reg 9641, PTX.Opnd.reg 9643] } } :=
  codeSlice_at shardCode_ok (i := 142) rfl

theorem code_2191 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2191]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9640, some 9642], srcs := [PTX.Opnd.reg 9631] } } :=
  codeSlice_at shardCode_ok (i := 143) rfl

theorem code_2192 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2192]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9640], srcs := [PTX.Opnd.reg 9640, PTX.Opnd.imm (-2048)] } } :=
  codeSlice_at shardCode_ok (i := 144) rfl

theorem code_2193 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2193]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9641], srcs := [PTX.Opnd.reg 9639, PTX.Opnd.imm 1030] } } :=
  codeSlice_at shardCode_ok (i := 145) rfl

theorem code_2194 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2194]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9631],
          srcs := [PTX.Opnd.reg 9640, PTX.Opnd.reg 9642] } } :=
  codeSlice_at shardCode_ok (i := 146) rfl

theorem code_2195 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2195]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9651],
          srcs := [PTX.Opnd.reg 9641, PTX.Opnd.reg 9643] } } :=
  codeSlice_at shardCode_ok (i := 147) rfl

theorem code_2196 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2196]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 9637], srcs := [PTX.Opnd.reg 2536, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 148) rfl

theorem code_2197 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2197]? = some
    { guard := some (9636, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9638,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9624), bdesc := PTX.Opnd.reg 9644,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 0, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 149) rfl

theorem code_2198 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2198]? = some
    { guard := some (9636, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9638,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9625), bdesc := PTX.Opnd.reg 9645,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 150) rfl

theorem code_2199 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2199]? = some
    { guard := some (9636, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9638,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9626), bdesc := PTX.Opnd.reg 9646,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 151) rfl

theorem code_2200 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2200]? = some
    { guard := some (9636, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9638,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9627), bdesc := PTX.Opnd.reg 9647,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 152) rfl

theorem code_2201 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2201]? = some
    { guard := some (9636, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9638,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9628), bdesc := PTX.Opnd.reg 9648,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 153) rfl

theorem code_2202 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2202]? = some
    { guard := some (9636, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9638,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9629), bdesc := PTX.Opnd.reg 9649,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 154) rfl

theorem code_2203 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2203]? = some
    { guard := some (9636, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9638,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9630), bdesc := PTX.Opnd.reg 9650,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 155) rfl

theorem code_2204 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2204]? = some
    { guard := some (9636, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9638,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9631), bdesc := PTX.Opnd.reg 9651,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 156) rfl

theorem code_2205 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2205]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 2561, some 382], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 157) rfl

theorem code_2206 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2206]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 383],
          srcs := [PTX.Opnd.reg 382] } } :=
  codeSlice_at shardCode_ok (i := 158) rfl

theorem code_2207 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2207]? = some
    { guard := some (383, false), op := PTX.Op.bra 2209 false } :=
  codeSlice_at shardCode_ok (i := 159) rfl

theorem code_2208 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2208]? = some
    { guard := none, op := PTX.Op.tcCommit (PTX.CtaGroup.one) 1188 0 none } :=
  codeSlice_at shardCode_ok (i := 160) rfl

theorem code_2209 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2209]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2563],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 161) rfl

theorem code_2210 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2210]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9652 2562 0 (PTX.Opnd.reg 2563) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 162) rfl

theorem code_2211 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2211]? = some
    { guard := some (9652, false), op := PTX.Op.bra 2213 true } :=
  codeSlice_at shardCode_ok (i := 163) rfl

theorem code_2212 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2212]? = some
    { guard := none, op := PTX.Op.bra 2210 true } :=
  codeSlice_at shardCode_ok (i := 164) rfl

theorem code_2213 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2213]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2565],
          srcs := [PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 165) rfl

theorem code_2214 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2214]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2602], srcs := [PTX.Opnd.reg 2565, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 166) rfl

theorem code_2215 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2215]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [none, some 9653], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 167) rfl

theorem code_2216 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2216]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9655],
          srcs := [PTX.Opnd.reg 2602] } } :=
  codeSlice_at shardCode_ok (i := 168) rfl

theorem code_2217 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2217]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9656],
          srcs := [PTX.Opnd.reg 2564] } } :=
  codeSlice_at shardCode_ok (i := 169) rfl

theorem code_2218 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2218]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9660],
          srcs := [PTX.Opnd.imm 1073758272] } } :=
  codeSlice_at shardCode_ok (i := 170) rfl

theorem code_2219 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2219]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9657, some 9659], srcs := [PTX.Opnd.reg 9624] } } :=
  codeSlice_at shardCode_ok (i := 171) rfl

theorem code_2220 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2220]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9657], srcs := [PTX.Opnd.reg 9657, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 172) rfl

theorem code_2221 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2221]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9624],
          srcs := [PTX.Opnd.reg 9657, PTX.Opnd.reg 9659] } } :=
  codeSlice_at shardCode_ok (i := 173) rfl

theorem code_2222 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2222]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9661],
          srcs := [PTX.Opnd.reg 9656, PTX.Opnd.reg 9660] } } :=
  codeSlice_at shardCode_ok (i := 174) rfl

theorem code_2223 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2223]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9657, some 9659], srcs := [PTX.Opnd.reg 9625] } } :=
  codeSlice_at shardCode_ok (i := 175) rfl

theorem code_2224 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2224]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9657], srcs := [PTX.Opnd.reg 9657, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 176) rfl

theorem code_2225 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2225]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9658], srcs := [PTX.Opnd.reg 9656, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 177) rfl

theorem code_2226 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2226]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9625],
          srcs := [PTX.Opnd.reg 9657, PTX.Opnd.reg 9659] } } :=
  codeSlice_at shardCode_ok (i := 178) rfl

theorem code_2227 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2227]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9662],
          srcs := [PTX.Opnd.reg 9658, PTX.Opnd.reg 9660] } } :=
  codeSlice_at shardCode_ok (i := 179) rfl

theorem code_2228 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2228]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9657, some 9659], srcs := [PTX.Opnd.reg 9626] } } :=
  codeSlice_at shardCode_ok (i := 180) rfl

theorem code_2229 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2229]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9657], srcs := [PTX.Opnd.reg 9657, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 181) rfl

theorem code_2230 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2230]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9658], srcs := [PTX.Opnd.reg 9656, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 182) rfl

theorem code_2231 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2231]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9626],
          srcs := [PTX.Opnd.reg 9657, PTX.Opnd.reg 9659] } } :=
  codeSlice_at shardCode_ok (i := 183) rfl

theorem code_2232 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2232]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9663],
          srcs := [PTX.Opnd.reg 9658, PTX.Opnd.reg 9660] } } :=
  codeSlice_at shardCode_ok (i := 184) rfl

theorem code_2233 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2233]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9657, some 9659], srcs := [PTX.Opnd.reg 9627] } } :=
  codeSlice_at shardCode_ok (i := 185) rfl

theorem code_2234 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2234]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9657], srcs := [PTX.Opnd.reg 9657, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 186) rfl

theorem code_2235 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2235]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9658], srcs := [PTX.Opnd.reg 9656, PTX.Opnd.imm 6] } } :=
  codeSlice_at shardCode_ok (i := 187) rfl

theorem code_2236 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2236]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9627],
          srcs := [PTX.Opnd.reg 9657, PTX.Opnd.reg 9659] } } :=
  codeSlice_at shardCode_ok (i := 188) rfl

theorem code_2237 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2237]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9664],
          srcs := [PTX.Opnd.reg 9658, PTX.Opnd.reg 9660] } } :=
  codeSlice_at shardCode_ok (i := 189) rfl

theorem code_2238 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2238]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9657, some 9659], srcs := [PTX.Opnd.reg 9628] } } :=
  codeSlice_at shardCode_ok (i := 190) rfl

theorem code_2239 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2239]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9657], srcs := [PTX.Opnd.reg 9657, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 191) rfl

theorem code_2240 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2240]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9658], srcs := [PTX.Opnd.reg 9656, PTX.Opnd.imm 1024] } } :=
  codeSlice_at shardCode_ok (i := 192) rfl

theorem code_2241 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2241]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9628],
          srcs := [PTX.Opnd.reg 9657, PTX.Opnd.reg 9659] } } :=
  codeSlice_at shardCode_ok (i := 193) rfl

theorem code_2242 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2242]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9665],
          srcs := [PTX.Opnd.reg 9658, PTX.Opnd.reg 9660] } } :=
  codeSlice_at shardCode_ok (i := 194) rfl

theorem code_2243 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2243]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9657, some 9659], srcs := [PTX.Opnd.reg 9629] } } :=
  codeSlice_at shardCode_ok (i := 195) rfl

theorem code_2244 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2244]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9657], srcs := [PTX.Opnd.reg 9657, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 196) rfl

theorem code_2245 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2245]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9658], srcs := [PTX.Opnd.reg 9656, PTX.Opnd.imm 1026] } } :=
  codeSlice_at shardCode_ok (i := 197) rfl

theorem code_2246 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2246]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9629],
          srcs := [PTX.Opnd.reg 9657, PTX.Opnd.reg 9659] } } :=
  codeSlice_at shardCode_ok (i := 198) rfl

theorem code_2247 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2247]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9666],
          srcs := [PTX.Opnd.reg 9658, PTX.Opnd.reg 9660] } } :=
  codeSlice_at shardCode_ok (i := 199) rfl

theorem code_2248 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2248]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9657, some 9659], srcs := [PTX.Opnd.reg 9630] } } :=
  codeSlice_at shardCode_ok (i := 200) rfl

theorem code_2249 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2249]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9657], srcs := [PTX.Opnd.reg 9657, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 201) rfl

theorem code_2250 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2250]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9658], srcs := [PTX.Opnd.reg 9656, PTX.Opnd.imm 1028] } } :=
  codeSlice_at shardCode_ok (i := 202) rfl

theorem code_2251 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2251]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9630],
          srcs := [PTX.Opnd.reg 9657, PTX.Opnd.reg 9659] } } :=
  codeSlice_at shardCode_ok (i := 203) rfl

theorem code_2252 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2252]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9667],
          srcs := [PTX.Opnd.reg 9658, PTX.Opnd.reg 9660] } } :=
  codeSlice_at shardCode_ok (i := 204) rfl

theorem code_2253 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2253]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9657, some 9659], srcs := [PTX.Opnd.reg 9631] } } :=
  codeSlice_at shardCode_ok (i := 205) rfl

theorem code_2254 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2254]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9657], srcs := [PTX.Opnd.reg 9657, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 206) rfl

theorem code_2255 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2255]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9658], srcs := [PTX.Opnd.reg 9656, PTX.Opnd.imm 1030] } } :=
  codeSlice_at shardCode_ok (i := 207) rfl

theorem code_2256 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2256]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9631],
          srcs := [PTX.Opnd.reg 9657, PTX.Opnd.reg 9659] } } :=
  codeSlice_at shardCode_ok (i := 208) rfl

theorem code_2257 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2257]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9668],
          srcs := [PTX.Opnd.reg 9658, PTX.Opnd.reg 9660] } } :=
  codeSlice_at shardCode_ok (i := 209) rfl

theorem code_2258 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2258]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 9654], srcs := [PTX.Opnd.reg 2563, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 210) rfl

theorem code_2259 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2259]? = some
    { guard := some (9653, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9655,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9624), bdesc := PTX.Opnd.reg 9661,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 0, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 211) rfl

theorem code_2260 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2260]? = some
    { guard := some (9653, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9655,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9625), bdesc := PTX.Opnd.reg 9662,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 212) rfl

theorem code_2261 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2261]? = some
    { guard := some (9653, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9655,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9626), bdesc := PTX.Opnd.reg 9663,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 213) rfl

theorem code_2262 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2262]? = some
    { guard := some (9653, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9655,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9627), bdesc := PTX.Opnd.reg 9664,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 214) rfl

theorem code_2263 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2263]? = some
    { guard := some (9653, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9655,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9628), bdesc := PTX.Opnd.reg 9665,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 215) rfl

theorem code_2264 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2264]? = some
    { guard := some (9653, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9655,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9629), bdesc := PTX.Opnd.reg 9666,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 216) rfl

theorem code_2265 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2265]? = some
    { guard := some (9653, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9655,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9630), bdesc := PTX.Opnd.reg 9667,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 217) rfl

theorem code_2266 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2266]? = some
    { guard := some (9653, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9655,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9631), bdesc := PTX.Opnd.reg 9668,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 218) rfl

theorem code_2267 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2267]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 2566, some 384], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 219) rfl

theorem code_2268 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2268]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 385],
          srcs := [PTX.Opnd.reg 384] } } :=
  codeSlice_at shardCode_ok (i := 220) rfl

theorem code_2269 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2269]? = some
    { guard := some (385, false), op := PTX.Op.bra 2271 false } :=
  codeSlice_at shardCode_ok (i := 221) rfl

theorem code_2270 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2270]? = some
    { guard := none, op := PTX.Op.tcCommit (PTX.CtaGroup.one) 2535 88 none } :=
  codeSlice_at shardCode_ok (i := 222) rfl

theorem code_2271 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2271]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 2567, some 386], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 223) rfl

theorem code_2272 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2272]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 387],
          srcs := [PTX.Opnd.reg 386] } } :=
  codeSlice_at shardCode_ok (i := 224) rfl

theorem code_2273 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2273]? = some
    { guard := some (387, false), op := PTX.Op.bra 2275 false } :=
  codeSlice_at shardCode_ok (i := 225) rfl

theorem code_2274 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2274]? = some
    { guard := none, op := PTX.Op.tcCommit (PTX.CtaGroup.one) 2535 56 none } :=
  codeSlice_at shardCode_ok (i := 226) rfl

theorem code_2275 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2275]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2610], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 96] } } :=
  codeSlice_at shardCode_ok (i := 227) rfl

theorem code_2276 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2276]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2614], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 112] } } :=
  codeSlice_at shardCode_ok (i := 228) rfl

theorem code_2277 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2277]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2615], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 104] } } :=
  codeSlice_at shardCode_ok (i := 229) rfl

theorem code_2278 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2278]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2618], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 120] } } :=
  codeSlice_at shardCode_ok (i := 230) rfl

theorem code_2279 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2279]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.lt) none, ty := PTX.DType.int (PTX.IType.s) 32,
          sat := false, dsts := [some 388], srcs := [PTX.Opnd.reg 1189, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 231) rfl

theorem code_2280 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2280]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7207],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 232) rfl

theorem code_2281 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2281]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7205],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 233) rfl

theorem code_2282 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2282]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7206],
          srcs := [PTX.Opnd.reg 7205] } } :=
  codeSlice_at shardCode_ok (i := 234) rfl

theorem code_2283 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2283]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7208],
          srcs := [PTX.Opnd.reg 7205] } } :=
  codeSlice_at shardCode_ok (i := 235) rfl

theorem code_2284 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2284]? = some
    { guard := some (388, false), op := PTX.Op.bra 2534 false } :=
  codeSlice_at shardCode_ok (i := 236) rfl

theorem code_2285 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2285]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1190], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.imm 88] } } :=
  codeSlice_at shardCode_ok (i := 237) rfl

theorem code_2286 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2286]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.neg, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7204], srcs := [PTX.Opnd.reg 1189] } } :=
  codeSlice_at shardCode_ok (i := 238) rfl

theorem code_2287 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2287]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7207],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 239) rfl

theorem code_2288 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2288]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7208],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 240) rfl

theorem code_2289 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2289]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7206],
          srcs := [PTX.Opnd.reg 7208] } } :=
  codeSlice_at shardCode_ok (i := 241) rfl

theorem code_2290 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2290]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7205],
          srcs := [PTX.Opnd.reg 7208] } } :=
  codeSlice_at shardCode_ok (i := 242) rfl

theorem code_2291 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2291]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2575], srcs := [PTX.Opnd.reg 7207, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 243) rfl

theorem code_2292 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2292]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1191], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 2575] } } :=
  codeSlice_at shardCode_ok (i := 244) rfl

theorem code_2293 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2293]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2568], srcs := [PTX.Opnd.reg 1191, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 245) rfl

theorem code_2294 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2294]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9669 2568 0 (PTX.Opnd.reg 7208) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 246) rfl

theorem code_2295 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2295]? = some
    { guard := some (9669, false), op := PTX.Op.bra 2297 true } :=
  codeSlice_at shardCode_ok (i := 247) rfl

theorem code_2296 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2296]? = some
    { guard := none, op := PTX.Op.bra 2294 true } :=
  codeSlice_at shardCode_ok (i := 248) rfl

theorem code_2297 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2297]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9670 2610 0 (PTX.Opnd.reg 7205) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 249) rfl

theorem code_2298 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2298]? = some
    { guard := some (9670, false), op := PTX.Op.bra 2300 true } :=
  codeSlice_at shardCode_ok (i := 250) rfl

theorem code_2299 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2299]? = some
    { guard := none, op := PTX.Op.bra 2297 true } :=
  codeSlice_at shardCode_ok (i := 251) rfl

theorem code_2300 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2300]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2576], srcs := [PTX.Opnd.reg 7207, PTX.Opnd.imm 15] } } :=
  codeSlice_at shardCode_ok (i := 252) rfl

theorem code_2301 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2301]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2577], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 2576] } } :=
  codeSlice_at shardCode_ok (i := 253) rfl

theorem code_2302 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2302]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2578], srcs := [PTX.Opnd.reg 2577, PTX.Opnd.imm 68608] } } :=
  codeSlice_at shardCode_ok (i := 254) rfl

theorem code_2303 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2303]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 2579], srcs := [PTX.Opnd.reg 2578, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 255) rfl

theorem code_2304 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2304]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2580], srcs := [PTX.Opnd.reg 2579, PTX.Opnd.imm 16320] } } :=
  codeSlice_at shardCode_ok (i := 256) rfl

theorem code_2305 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2305]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2581], srcs := [PTX.Opnd.reg 2580, PTX.Opnd.imm 67108864] } } :=
  codeSlice_at shardCode_ok (i := 257) rfl

theorem code_2306 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2306]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2582],
          srcs := [PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 258) rfl

theorem code_2307 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2307]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2569], srcs := [PTX.Opnd.reg 2582, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 259) rfl

theorem code_2308 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2308]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2595], srcs := [PTX.Opnd.reg 2581, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 260) rfl

theorem code_2309 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2309]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2583],
          srcs := [PTX.Opnd.imm 256] } } :=
  codeSlice_at shardCode_ok (i := 261) rfl

theorem code_2310 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2310]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2570], srcs := [PTX.Opnd.reg 2583, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 262) rfl

theorem code_2311 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2311]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [none, some 9671], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 263) rfl

theorem code_2312 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2312]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9673],
          srcs := [PTX.Opnd.imm 136381584] } } :=
  codeSlice_at shardCode_ok (i := 264) rfl

theorem code_2313 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2313]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9674],
          srcs := [PTX.Opnd.reg 2570] } } :=
  codeSlice_at shardCode_ok (i := 265) rfl

theorem code_2314 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2314]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9675],
          srcs := [PTX.Opnd.reg 2569] } } :=
  codeSlice_at shardCode_ok (i := 266) rfl

theorem code_2315 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2315]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9676],
          srcs := [PTX.Opnd.reg 2595] } } :=
  codeSlice_at shardCode_ok (i := 267) rfl

theorem code_2316 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2316]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9678],
          srcs := [PTX.Opnd.imm 1073758272] } } :=
  codeSlice_at shardCode_ok (i := 268) rfl

theorem code_2317 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2317]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9679],
          srcs := [PTX.Opnd.reg 9676, PTX.Opnd.reg 9678] } } :=
  codeSlice_at shardCode_ok (i := 269) rfl

theorem code_2318 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2318]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 9672], srcs := [PTX.Opnd.reg 7206, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 270) rfl

theorem code_2319 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2319]? = some
    { guard := some (9671, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9674,
          a := PTX.TcMmaA.tmem 9675 0, bdesc := PTX.Opnd.reg 9679, idesc := PTX.Opnd.reg 9673,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.reg 9672, zeroColumnMask := none,
          collectorA := PTX.MmaCollector.discard, collectorB := PTX.MmaCollector.discard,
          bBuffer := 0, ashift := false, sparse := none, scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 271) rfl

theorem code_2320 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2320]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 9677], srcs := [PTX.Opnd.reg 9676, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 272) rfl

theorem code_2321 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2321]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9679],
          srcs := [PTX.Opnd.reg 9677, PTX.Opnd.reg 9678] } } :=
  codeSlice_at shardCode_ok (i := 273) rfl

theorem code_2322 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2322]? = some
    { guard := some (9671, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9674,
          a := PTX.TcMmaA.tmem 9675 8, bdesc := PTX.Opnd.reg 9679, idesc := PTX.Opnd.reg 9673,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 274) rfl

theorem code_2323 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2323]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 9677], srcs := [PTX.Opnd.reg 9676, PTX.Opnd.imm 256] } } :=
  codeSlice_at shardCode_ok (i := 275) rfl

theorem code_2324 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2324]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9679],
          srcs := [PTX.Opnd.reg 9677, PTX.Opnd.reg 9678] } } :=
  codeSlice_at shardCode_ok (i := 276) rfl

theorem code_2325 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2325]? = some
    { guard := some (9671, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9674,
          a := PTX.TcMmaA.tmem 9675 16, bdesc := PTX.Opnd.reg 9679, idesc := PTX.Opnd.reg 9673,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 277) rfl

theorem code_2326 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2326]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 9677], srcs := [PTX.Opnd.reg 9676, PTX.Opnd.imm 384] } } :=
  codeSlice_at shardCode_ok (i := 278) rfl

theorem code_2327 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2327]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9679],
          srcs := [PTX.Opnd.reg 9677, PTX.Opnd.reg 9678] } } :=
  codeSlice_at shardCode_ok (i := 279) rfl

theorem code_2328 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2328]? = some
    { guard := some (9671, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9674,
          a := PTX.TcMmaA.tmem 9675 24, bdesc := PTX.Opnd.reg 9679, idesc := PTX.Opnd.reg 9673,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 280) rfl

theorem code_2329 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2329]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 9677], srcs := [PTX.Opnd.reg 9676, PTX.Opnd.imm 512] } } :=
  codeSlice_at shardCode_ok (i := 281) rfl

theorem code_2330 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2330]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9679],
          srcs := [PTX.Opnd.reg 9677, PTX.Opnd.reg 9678] } } :=
  codeSlice_at shardCode_ok (i := 282) rfl

theorem code_2331 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2331]? = some
    { guard := some (9671, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9674,
          a := PTX.TcMmaA.tmem 9675 32, bdesc := PTX.Opnd.reg 9679, idesc := PTX.Opnd.reg 9673,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 283) rfl

theorem code_2332 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2332]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 9677], srcs := [PTX.Opnd.reg 9676, PTX.Opnd.imm 640] } } :=
  codeSlice_at shardCode_ok (i := 284) rfl

theorem code_2333 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2333]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9679],
          srcs := [PTX.Opnd.reg 9677, PTX.Opnd.reg 9678] } } :=
  codeSlice_at shardCode_ok (i := 285) rfl

theorem code_2334 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2334]? = some
    { guard := some (9671, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9674,
          a := PTX.TcMmaA.tmem 9675 40, bdesc := PTX.Opnd.reg 9679, idesc := PTX.Opnd.reg 9673,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 286) rfl

theorem code_2335 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2335]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9680 2614 0 (PTX.Opnd.reg 7205) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 287) rfl

theorem code_2336 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2336]? = some
    { guard := some (9680, false), op := PTX.Op.bra 2338 false } :=
  codeSlice_at shardCode_ok (i := 288) rfl

theorem code_2337 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2337]? = some
    { guard := none, op := PTX.Op.bra 2335 false } :=
  codeSlice_at shardCode_ok (i := 289) rfl

theorem code_2338 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2338]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 9677], srcs := [PTX.Opnd.reg 9677, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 290) rfl

theorem code_2339 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2339]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9679],
          srcs := [PTX.Opnd.reg 9677, PTX.Opnd.reg 9678] } } :=
  codeSlice_at shardCode_ok (i := 291) rfl

theorem code_2340 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2340]? = some
    { guard := some (9671, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9674,
          a := PTX.TcMmaA.tmem 9675 48, bdesc := PTX.Opnd.reg 9679, idesc := PTX.Opnd.reg 9673,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 292) rfl

theorem code_2341 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2341]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 9677], srcs := [PTX.Opnd.reg 9677, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 293) rfl

theorem code_2342 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2342]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9679],
          srcs := [PTX.Opnd.reg 9677, PTX.Opnd.reg 9678] } } :=
  codeSlice_at shardCode_ok (i := 294) rfl

theorem code_2343 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2343]? = some
    { guard := some (9671, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9674,
          a := PTX.TcMmaA.tmem 9675 56, bdesc := PTX.Opnd.reg 9679, idesc := PTX.Opnd.reg 9673,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 295) rfl

theorem code_2344 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2344]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2584], srcs := [PTX.Opnd.reg 7207, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 296) rfl

theorem code_2345 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2345]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 389], srcs := [PTX.Opnd.reg 2584, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 297) rfl

theorem code_2346 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2346]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 1192],
          srcs := [PTX.Opnd.imm 0, PTX.Opnd.reg 2584, PTX.Opnd.reg 389] } } :=
  codeSlice_at shardCode_ok (i := 298) rfl

theorem code_2347 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2347]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2585],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 389] } } :=
  codeSlice_at shardCode_ok (i := 299) rfl

theorem code_2348 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2348]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2572], srcs := [PTX.Opnd.reg 7208, PTX.Opnd.reg 2585] } } :=
  codeSlice_at shardCode_ok (i := 300) rfl

theorem code_2349 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2349]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2586], srcs := [PTX.Opnd.reg 1192, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 301) rfl

theorem code_2350 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2350]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1193], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 2586] } } :=
  codeSlice_at shardCode_ok (i := 302) rfl

theorem code_2351 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2351]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2571], srcs := [PTX.Opnd.reg 1193, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 303) rfl

theorem code_2352 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2352]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9681 2571 0 (PTX.Opnd.reg 2572) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 304) rfl

theorem code_2353 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2353]? = some
    { guard := some (9681, false), op := PTX.Op.bra 2355 true } :=
  codeSlice_at shardCode_ok (i := 305) rfl

theorem code_2354 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2354]? = some
    { guard := none, op := PTX.Op.bra 2352 true } :=
  codeSlice_at shardCode_ok (i := 306) rfl

theorem code_2355 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2355]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2587], srcs := [PTX.Opnd.reg 1192, PTX.Opnd.imm 15] } } :=
  codeSlice_at shardCode_ok (i := 307) rfl

theorem code_2356 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2356]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2588], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 2587] } } :=
  codeSlice_at shardCode_ok (i := 308) rfl

theorem code_2357 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2357]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2589], srcs := [PTX.Opnd.reg 2588, PTX.Opnd.imm 68608] } } :=
  codeSlice_at shardCode_ok (i := 309) rfl

theorem code_2358 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2358]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 2590], srcs := [PTX.Opnd.reg 2589, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 310) rfl

theorem code_2359 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2359]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2591], srcs := [PTX.Opnd.reg 2590, PTX.Opnd.imm 16320] } } :=
  codeSlice_at shardCode_ok (i := 311) rfl

theorem code_2360 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2360]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2592], srcs := [PTX.Opnd.reg 2591, PTX.Opnd.imm 65536] } } :=
  codeSlice_at shardCode_ok (i := 312) rfl

theorem code_2361 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2361]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2600], srcs := [PTX.Opnd.reg 2592, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 313) rfl

theorem code_2362 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2362]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2573],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 314) rfl

theorem code_2363 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2363]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [none, some 9682], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 315) rfl

theorem code_2364 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2364]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9684],
          srcs := [PTX.Opnd.reg 2574] } } :=
  codeSlice_at shardCode_ok (i := 316) rfl

theorem code_2365 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2365]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9685],
          srcs := [PTX.Opnd.reg 2600] } } :=
  codeSlice_at shardCode_ok (i := 317) rfl

theorem code_2366 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2366]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9689],
          srcs := [PTX.Opnd.imm 1073758272] } } :=
  codeSlice_at shardCode_ok (i := 318) rfl

theorem code_2367 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2367]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9686, some 9688], srcs := [PTX.Opnd.reg 9624] } } :=
  codeSlice_at shardCode_ok (i := 319) rfl

theorem code_2368 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2368]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9686], srcs := [PTX.Opnd.reg 9686, PTX.Opnd.imm (-2048)] } } :=
  codeSlice_at shardCode_ok (i := 320) rfl

theorem code_2369 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2369]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9624],
          srcs := [PTX.Opnd.reg 9686, PTX.Opnd.reg 9688] } } :=
  codeSlice_at shardCode_ok (i := 321) rfl

theorem code_2370 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2370]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9690],
          srcs := [PTX.Opnd.reg 9685, PTX.Opnd.reg 9689] } } :=
  codeSlice_at shardCode_ok (i := 322) rfl

theorem code_2371 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2371]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9686, some 9688], srcs := [PTX.Opnd.reg 9625] } } :=
  codeSlice_at shardCode_ok (i := 323) rfl

theorem code_2372 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2372]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9686], srcs := [PTX.Opnd.reg 9686, PTX.Opnd.imm (-2048)] } } :=
  codeSlice_at shardCode_ok (i := 324) rfl

theorem code_2373 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2373]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9687], srcs := [PTX.Opnd.reg 9685, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 325) rfl

theorem code_2374 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2374]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9625],
          srcs := [PTX.Opnd.reg 9686, PTX.Opnd.reg 9688] } } :=
  codeSlice_at shardCode_ok (i := 326) rfl

theorem code_2375 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2375]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9691],
          srcs := [PTX.Opnd.reg 9687, PTX.Opnd.reg 9689] } } :=
  codeSlice_at shardCode_ok (i := 327) rfl

theorem code_2376 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2376]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9686, some 9688], srcs := [PTX.Opnd.reg 9626] } } :=
  codeSlice_at shardCode_ok (i := 328) rfl

theorem code_2377 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2377]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9686], srcs := [PTX.Opnd.reg 9686, PTX.Opnd.imm (-2048)] } } :=
  codeSlice_at shardCode_ok (i := 329) rfl

theorem code_2378 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2378]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9687], srcs := [PTX.Opnd.reg 9685, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 330) rfl

theorem code_2379 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2379]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9626],
          srcs := [PTX.Opnd.reg 9686, PTX.Opnd.reg 9688] } } :=
  codeSlice_at shardCode_ok (i := 331) rfl

theorem code_2380 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2380]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9692],
          srcs := [PTX.Opnd.reg 9687, PTX.Opnd.reg 9689] } } :=
  codeSlice_at shardCode_ok (i := 332) rfl

theorem code_2381 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2381]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9686, some 9688], srcs := [PTX.Opnd.reg 9627] } } :=
  codeSlice_at shardCode_ok (i := 333) rfl

theorem code_2382 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2382]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9686], srcs := [PTX.Opnd.reg 9686, PTX.Opnd.imm (-2048)] } } :=
  codeSlice_at shardCode_ok (i := 334) rfl

theorem code_2383 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2383]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9687], srcs := [PTX.Opnd.reg 9685, PTX.Opnd.imm 6] } } :=
  codeSlice_at shardCode_ok (i := 335) rfl

theorem code_2384 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2384]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9627],
          srcs := [PTX.Opnd.reg 9686, PTX.Opnd.reg 9688] } } :=
  codeSlice_at shardCode_ok (i := 336) rfl

theorem code_2385 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2385]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9693],
          srcs := [PTX.Opnd.reg 9687, PTX.Opnd.reg 9689] } } :=
  codeSlice_at shardCode_ok (i := 337) rfl

theorem code_2386 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2386]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9686, some 9688], srcs := [PTX.Opnd.reg 9628] } } :=
  codeSlice_at shardCode_ok (i := 338) rfl

theorem code_2387 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2387]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9686], srcs := [PTX.Opnd.reg 9686, PTX.Opnd.imm (-2048)] } } :=
  codeSlice_at shardCode_ok (i := 339) rfl

theorem code_2388 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2388]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9687], srcs := [PTX.Opnd.reg 9685, PTX.Opnd.imm 1024] } } :=
  codeSlice_at shardCode_ok (i := 340) rfl

theorem code_2389 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2389]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9628],
          srcs := [PTX.Opnd.reg 9686, PTX.Opnd.reg 9688] } } :=
  codeSlice_at shardCode_ok (i := 341) rfl

theorem code_2390 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2390]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9694],
          srcs := [PTX.Opnd.reg 9687, PTX.Opnd.reg 9689] } } :=
  codeSlice_at shardCode_ok (i := 342) rfl

theorem code_2391 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2391]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9686, some 9688], srcs := [PTX.Opnd.reg 9629] } } :=
  codeSlice_at shardCode_ok (i := 343) rfl

theorem code_2392 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2392]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9686], srcs := [PTX.Opnd.reg 9686, PTX.Opnd.imm (-2048)] } } :=
  codeSlice_at shardCode_ok (i := 344) rfl

theorem code_2393 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2393]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9687], srcs := [PTX.Opnd.reg 9685, PTX.Opnd.imm 1026] } } :=
  codeSlice_at shardCode_ok (i := 345) rfl

theorem code_2394 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2394]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9629],
          srcs := [PTX.Opnd.reg 9686, PTX.Opnd.reg 9688] } } :=
  codeSlice_at shardCode_ok (i := 346) rfl

theorem code_2395 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2395]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9695],
          srcs := [PTX.Opnd.reg 9687, PTX.Opnd.reg 9689] } } :=
  codeSlice_at shardCode_ok (i := 347) rfl

theorem code_2396 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2396]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9686, some 9688], srcs := [PTX.Opnd.reg 9630] } } :=
  codeSlice_at shardCode_ok (i := 348) rfl

theorem code_2397 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2397]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9686], srcs := [PTX.Opnd.reg 9686, PTX.Opnd.imm (-2048)] } } :=
  codeSlice_at shardCode_ok (i := 349) rfl

theorem code_2398 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2398]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9687], srcs := [PTX.Opnd.reg 9685, PTX.Opnd.imm 1028] } } :=
  codeSlice_at shardCode_ok (i := 350) rfl

theorem code_2399 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2399]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9630],
          srcs := [PTX.Opnd.reg 9686, PTX.Opnd.reg 9688] } } :=
  codeSlice_at shardCode_ok (i := 351) rfl

theorem code_2400 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2400]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9696],
          srcs := [PTX.Opnd.reg 9687, PTX.Opnd.reg 9689] } } :=
  codeSlice_at shardCode_ok (i := 352) rfl

theorem code_2401 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2401]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9686, some 9688], srcs := [PTX.Opnd.reg 9631] } } :=
  codeSlice_at shardCode_ok (i := 353) rfl

theorem code_2402 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2402]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9686], srcs := [PTX.Opnd.reg 9686, PTX.Opnd.imm (-2048)] } } :=
  codeSlice_at shardCode_ok (i := 354) rfl

theorem code_2403 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2403]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9687], srcs := [PTX.Opnd.reg 9685, PTX.Opnd.imm 1030] } } :=
  codeSlice_at shardCode_ok (i := 355) rfl

theorem code_2404 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2404]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9631],
          srcs := [PTX.Opnd.reg 9686, PTX.Opnd.reg 9688] } } :=
  codeSlice_at shardCode_ok (i := 356) rfl

theorem code_2405 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2405]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9697],
          srcs := [PTX.Opnd.reg 9687, PTX.Opnd.reg 9689] } } :=
  codeSlice_at shardCode_ok (i := 357) rfl

theorem code_2406 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2406]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 9683], srcs := [PTX.Opnd.reg 2573, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 358) rfl

theorem code_2407 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2407]? = some
    { guard := some (9682, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9684,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9624), bdesc := PTX.Opnd.reg 9690,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 0, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 359) rfl

theorem code_2408 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2408]? = some
    { guard := some (9682, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9684,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9625), bdesc := PTX.Opnd.reg 9691,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 360) rfl

theorem code_2409 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2409]? = some
    { guard := some (9682, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9684,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9626), bdesc := PTX.Opnd.reg 9692,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 361) rfl

theorem code_2410 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2410]? = some
    { guard := some (9682, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9684,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9627), bdesc := PTX.Opnd.reg 9693,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 362) rfl

theorem code_2411 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2411]? = some
    { guard := some (9682, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9684,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9628), bdesc := PTX.Opnd.reg 9694,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 363) rfl

theorem code_2412 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2412]? = some
    { guard := some (9682, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9684,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9629), bdesc := PTX.Opnd.reg 9695,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 364) rfl

theorem code_2413 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2413]? = some
    { guard := some (9682, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9684,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9630), bdesc := PTX.Opnd.reg 9696,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 365) rfl

theorem code_2414 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2414]? = some
    { guard := some (9682, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9684,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9631), bdesc := PTX.Opnd.reg 9697,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 366) rfl

theorem code_2415 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2415]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 2593, some 390], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 367) rfl

theorem code_2416 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2416]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 391],
          srcs := [PTX.Opnd.reg 390] } } :=
  codeSlice_at shardCode_ok (i := 368) rfl

theorem code_2417 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2417]? = some
    { guard := some (391, false), op := PTX.Op.bra 2419 false } :=
  codeSlice_at shardCode_ok (i := 369) rfl

theorem code_2418 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2418]? = some
    { guard := none, op := PTX.Op.tcCommit (PTX.CtaGroup.one) 1188 0 none } :=
  codeSlice_at shardCode_ok (i := 370) rfl

theorem code_2419 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2419]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9698 2615 0 (PTX.Opnd.reg 7205) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 371) rfl

theorem code_2420 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2420]? = some
    { guard := some (9698, false), op := PTX.Op.bra 2422 true } :=
  codeSlice_at shardCode_ok (i := 372) rfl

theorem code_2421 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2421]? = some
    { guard := none, op := PTX.Op.bra 2419 true } :=
  codeSlice_at shardCode_ok (i := 373) rfl

theorem code_2422 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2422]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2597],
          srcs := [PTX.Opnd.imm 192] } } :=
  codeSlice_at shardCode_ok (i := 374) rfl

theorem code_2423 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2423]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2594], srcs := [PTX.Opnd.reg 2597, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 375) rfl

theorem code_2424 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2424]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2598],
          srcs := [PTX.Opnd.imm 384] } } :=
  codeSlice_at shardCode_ok (i := 376) rfl

theorem code_2425 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2425]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2596], srcs := [PTX.Opnd.reg 2598, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 377) rfl

theorem code_2426 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2426]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [none, some 9699], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 378) rfl

theorem code_2427 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2427]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9701],
          srcs := [PTX.Opnd.imm 136381584] } } :=
  codeSlice_at shardCode_ok (i := 379) rfl

theorem code_2428 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2428]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9702],
          srcs := [PTX.Opnd.reg 2596] } } :=
  codeSlice_at shardCode_ok (i := 380) rfl

theorem code_2429 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2429]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9703],
          srcs := [PTX.Opnd.reg 2594] } } :=
  codeSlice_at shardCode_ok (i := 381) rfl

theorem code_2430 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2430]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9704],
          srcs := [PTX.Opnd.reg 2595] } } :=
  codeSlice_at shardCode_ok (i := 382) rfl

theorem code_2431 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2431]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9706],
          srcs := [PTX.Opnd.imm 1073758272] } } :=
  codeSlice_at shardCode_ok (i := 383) rfl

theorem code_2432 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2432]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9707],
          srcs := [PTX.Opnd.reg 9704, PTX.Opnd.reg 9706] } } :=
  codeSlice_at shardCode_ok (i := 384) rfl

theorem code_2433 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2433]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 9700], srcs := [PTX.Opnd.reg 7206, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 385) rfl

theorem code_2434 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2434]? = some
    { guard := some (9699, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9702,
          a := PTX.TcMmaA.tmem 9703 0, bdesc := PTX.Opnd.reg 9707, idesc := PTX.Opnd.reg 9701,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.reg 9700, zeroColumnMask := none,
          collectorA := PTX.MmaCollector.discard, collectorB := PTX.MmaCollector.discard,
          bBuffer := 0, ashift := false, sparse := none, scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 386) rfl

theorem code_2435 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2435]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 9705], srcs := [PTX.Opnd.reg 9704, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 387) rfl

theorem code_2436 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2436]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9707],
          srcs := [PTX.Opnd.reg 9705, PTX.Opnd.reg 9706] } } :=
  codeSlice_at shardCode_ok (i := 388) rfl

theorem code_2437 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2437]? = some
    { guard := some (9699, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9702,
          a := PTX.TcMmaA.tmem 9703 8, bdesc := PTX.Opnd.reg 9707, idesc := PTX.Opnd.reg 9701,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 389) rfl

theorem code_2438 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2438]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 9705], srcs := [PTX.Opnd.reg 9704, PTX.Opnd.imm 256] } } :=
  codeSlice_at shardCode_ok (i := 390) rfl

theorem code_2439 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2439]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9707],
          srcs := [PTX.Opnd.reg 9705, PTX.Opnd.reg 9706] } } :=
  codeSlice_at shardCode_ok (i := 391) rfl

theorem code_2440 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2440]? = some
    { guard := some (9699, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9702,
          a := PTX.TcMmaA.tmem 9703 16, bdesc := PTX.Opnd.reg 9707, idesc := PTX.Opnd.reg 9701,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 392) rfl

theorem code_2441 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2441]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 9705], srcs := [PTX.Opnd.reg 9704, PTX.Opnd.imm 384] } } :=
  codeSlice_at shardCode_ok (i := 393) rfl

theorem code_2442 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2442]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9707],
          srcs := [PTX.Opnd.reg 9705, PTX.Opnd.reg 9706] } } :=
  codeSlice_at shardCode_ok (i := 394) rfl

theorem code_2443 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2443]? = some
    { guard := some (9699, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9702,
          a := PTX.TcMmaA.tmem 9703 24, bdesc := PTX.Opnd.reg 9707, idesc := PTX.Opnd.reg 9701,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 395) rfl

theorem code_2444 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2444]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 9705], srcs := [PTX.Opnd.reg 9704, PTX.Opnd.imm 512] } } :=
  codeSlice_at shardCode_ok (i := 396) rfl

theorem code_2445 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2445]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9707],
          srcs := [PTX.Opnd.reg 9705, PTX.Opnd.reg 9706] } } :=
  codeSlice_at shardCode_ok (i := 397) rfl

theorem code_2446 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2446]? = some
    { guard := some (9699, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9702,
          a := PTX.TcMmaA.tmem 9703 32, bdesc := PTX.Opnd.reg 9707, idesc := PTX.Opnd.reg 9701,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 398) rfl

theorem code_2447 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2447]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 9705], srcs := [PTX.Opnd.reg 9704, PTX.Opnd.imm 640] } } :=
  codeSlice_at shardCode_ok (i := 399) rfl

theorem code_2448 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2448]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9707],
          srcs := [PTX.Opnd.reg 9705, PTX.Opnd.reg 9706] } } :=
  codeSlice_at shardCode_ok (i := 400) (by kernel_rfl)

theorem code_2449 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2449]? = some
    { guard := some (9699, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9702,
          a := PTX.TcMmaA.tmem 9703 40, bdesc := PTX.Opnd.reg 9707, idesc := PTX.Opnd.reg 9701,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 401) (by kernel_rfl)

theorem code_2450 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2450]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9708 2618 0 (PTX.Opnd.reg 7205) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 402) (by kernel_rfl)

theorem code_2451 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2451]? = some
    { guard := some (9708, false), op := PTX.Op.bra 2453 false } :=
  codeSlice_at shardCode_ok (i := 403) (by kernel_rfl)

theorem code_2452 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2452]? = some
    { guard := none, op := PTX.Op.bra 2450 false } :=
  codeSlice_at shardCode_ok (i := 404) (by kernel_rfl)

theorem code_2453 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2453]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 9705], srcs := [PTX.Opnd.reg 9705, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 405) (by kernel_rfl)

theorem code_2454 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2454]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9707],
          srcs := [PTX.Opnd.reg 9705, PTX.Opnd.reg 9706] } } :=
  codeSlice_at shardCode_ok (i := 406) (by kernel_rfl)

theorem code_2455 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2455]? = some
    { guard := some (9699, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9702,
          a := PTX.TcMmaA.tmem 9703 48, bdesc := PTX.Opnd.reg 9707, idesc := PTX.Opnd.reg 9701,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 407) (by kernel_rfl)

theorem code_2456 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2456]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 9705], srcs := [PTX.Opnd.reg 9705, PTX.Opnd.imm 128] } } :=
  codeSlice_at shardCode_ok (i := 408) (by kernel_rfl)

theorem code_2457 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2457]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9707],
          srcs := [PTX.Opnd.reg 9705, PTX.Opnd.reg 9706] } } :=
  codeSlice_at shardCode_ok (i := 409) (by kernel_rfl)

theorem code_2458 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2458]? = some
    { guard := some (9699, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9702,
          a := PTX.TcMmaA.tmem 9703 56, bdesc := PTX.Opnd.reg 9707, idesc := PTX.Opnd.reg 9701,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 410) (by kernel_rfl)

theorem code_2459 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2459]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 2599, some 392], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 411) (by kernel_rfl)

theorem code_2460 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2460]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 393],
          srcs := [PTX.Opnd.reg 392] } } :=
  codeSlice_at shardCode_ok (i := 412) (by kernel_rfl)

theorem code_2461 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2461]? = some
    { guard := some (393, false), op := PTX.Op.bra 2463 false } :=
  codeSlice_at shardCode_ok (i := 413) (by kernel_rfl)

theorem code_2462 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2462]? = some
    { guard := none, op := PTX.Op.tcCommit (PTX.CtaGroup.one) 1191 56 none } :=
  codeSlice_at shardCode_ok (i := 414) (by kernel_rfl)

theorem code_2463 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2463]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2601],
          srcs := [PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 415) (by kernel_rfl)

theorem code_2464 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2464]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [none, some 9709], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 416) (by kernel_rfl)

theorem code_2465 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2465]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9711],
          srcs := [PTX.Opnd.reg 2602] } } :=
  codeSlice_at shardCode_ok (i := 417) (by kernel_rfl)

theorem code_2466 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2466]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9712],
          srcs := [PTX.Opnd.reg 2600] } } :=
  codeSlice_at shardCode_ok (i := 418) (by kernel_rfl)

theorem code_2467 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2467]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 9716],
          srcs := [PTX.Opnd.imm 1073758272] } } :=
  codeSlice_at shardCode_ok (i := 419) (by kernel_rfl)

theorem code_2468 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2468]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9713, some 9715], srcs := [PTX.Opnd.reg 9624] } } :=
  codeSlice_at shardCode_ok (i := 420) (by kernel_rfl)

theorem code_2469 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2469]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9713], srcs := [PTX.Opnd.reg 9713, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 421) (by kernel_rfl)

theorem code_2470 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2470]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9624],
          srcs := [PTX.Opnd.reg 9713, PTX.Opnd.reg 9715] } } :=
  codeSlice_at shardCode_ok (i := 422) (by kernel_rfl)

theorem code_2471 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2471]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9717],
          srcs := [PTX.Opnd.reg 9712, PTX.Opnd.reg 9716] } } :=
  codeSlice_at shardCode_ok (i := 423) (by kernel_rfl)

theorem code_2472 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2472]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9713, some 9715], srcs := [PTX.Opnd.reg 9625] } } :=
  codeSlice_at shardCode_ok (i := 424) (by kernel_rfl)

theorem code_2473 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2473]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9713], srcs := [PTX.Opnd.reg 9713, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 425) (by kernel_rfl)

theorem code_2474 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2474]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9714], srcs := [PTX.Opnd.reg 9712, PTX.Opnd.imm 2] } } :=
  codeSlice_at shardCode_ok (i := 426) (by kernel_rfl)

theorem code_2475 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2475]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9625],
          srcs := [PTX.Opnd.reg 9713, PTX.Opnd.reg 9715] } } :=
  codeSlice_at shardCode_ok (i := 427) (by kernel_rfl)

theorem code_2476 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2476]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9718],
          srcs := [PTX.Opnd.reg 9714, PTX.Opnd.reg 9716] } } :=
  codeSlice_at shardCode_ok (i := 428) (by kernel_rfl)

theorem code_2477 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2477]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9713, some 9715], srcs := [PTX.Opnd.reg 9626] } } :=
  codeSlice_at shardCode_ok (i := 429) (by kernel_rfl)

theorem code_2478 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2478]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9713], srcs := [PTX.Opnd.reg 9713, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 430) (by kernel_rfl)

theorem code_2479 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2479]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9714], srcs := [PTX.Opnd.reg 9712, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 431) (by kernel_rfl)

theorem code_2480 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2480]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9626],
          srcs := [PTX.Opnd.reg 9713, PTX.Opnd.reg 9715] } } :=
  codeSlice_at shardCode_ok (i := 432) (by kernel_rfl)

theorem code_2481 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2481]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9719],
          srcs := [PTX.Opnd.reg 9714, PTX.Opnd.reg 9716] } } :=
  codeSlice_at shardCode_ok (i := 433) (by kernel_rfl)

theorem code_2482 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2482]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9713, some 9715], srcs := [PTX.Opnd.reg 9627] } } :=
  codeSlice_at shardCode_ok (i := 434) (by kernel_rfl)

theorem code_2483 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2483]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9713], srcs := [PTX.Opnd.reg 9713, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 435) (by kernel_rfl)

theorem code_2484 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2484]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9714], srcs := [PTX.Opnd.reg 9712, PTX.Opnd.imm 6] } } :=
  codeSlice_at shardCode_ok (i := 436) (by kernel_rfl)

theorem code_2485 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2485]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9627],
          srcs := [PTX.Opnd.reg 9713, PTX.Opnd.reg 9715] } } :=
  codeSlice_at shardCode_ok (i := 437) (by kernel_rfl)

theorem code_2486 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2486]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9720],
          srcs := [PTX.Opnd.reg 9714, PTX.Opnd.reg 9716] } } :=
  codeSlice_at shardCode_ok (i := 438) (by kernel_rfl)

theorem code_2487 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2487]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9713, some 9715], srcs := [PTX.Opnd.reg 9628] } } :=
  codeSlice_at shardCode_ok (i := 439) (by kernel_rfl)

theorem code_2488 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2488]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9713], srcs := [PTX.Opnd.reg 9713, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 440) (by kernel_rfl)

theorem code_2489 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2489]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9714], srcs := [PTX.Opnd.reg 9712, PTX.Opnd.imm 1024] } } :=
  codeSlice_at shardCode_ok (i := 441) (by kernel_rfl)

theorem code_2490 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2490]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9628],
          srcs := [PTX.Opnd.reg 9713, PTX.Opnd.reg 9715] } } :=
  codeSlice_at shardCode_ok (i := 442) (by kernel_rfl)

theorem code_2491 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2491]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9721],
          srcs := [PTX.Opnd.reg 9714, PTX.Opnd.reg 9716] } } :=
  codeSlice_at shardCode_ok (i := 443) (by kernel_rfl)

theorem code_2492 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2492]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9713, some 9715], srcs := [PTX.Opnd.reg 9629] } } :=
  codeSlice_at shardCode_ok (i := 444) (by kernel_rfl)

theorem code_2493 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2493]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9713], srcs := [PTX.Opnd.reg 9713, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 445) (by kernel_rfl)

theorem code_2494 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2494]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9714], srcs := [PTX.Opnd.reg 9712, PTX.Opnd.imm 1026] } } :=
  codeSlice_at shardCode_ok (i := 446) (by kernel_rfl)

theorem code_2495 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2495]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9629],
          srcs := [PTX.Opnd.reg 9713, PTX.Opnd.reg 9715] } } :=
  codeSlice_at shardCode_ok (i := 447) (by kernel_rfl)

theorem code_2496 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2496]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9722],
          srcs := [PTX.Opnd.reg 9714, PTX.Opnd.reg 9716] } } :=
  codeSlice_at shardCode_ok (i := 448) (by kernel_rfl)

theorem code_2497 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2497]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9713, some 9715], srcs := [PTX.Opnd.reg 9630] } } :=
  codeSlice_at shardCode_ok (i := 449) (by kernel_rfl)

theorem code_2498 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2498]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9713], srcs := [PTX.Opnd.reg 9713, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 450) (by kernel_rfl)

theorem code_2499 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2499]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9714], srcs := [PTX.Opnd.reg 9712, PTX.Opnd.imm 1028] } } :=
  codeSlice_at shardCode_ok (i := 451) (by kernel_rfl)

theorem code_2500 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2500]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9630],
          srcs := [PTX.Opnd.reg 9713, PTX.Opnd.reg 9715] } } :=
  codeSlice_at shardCode_ok (i := 452) (by kernel_rfl)

theorem code_2501 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2501]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9723],
          srcs := [PTX.Opnd.reg 9714, PTX.Opnd.reg 9716] } } :=
  codeSlice_at shardCode_ok (i := 453) (by kernel_rfl)

theorem code_2502 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2502]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.unpack, ty := PTX.DType.int (PTX.IType.b) 64,
          dsts := [some 9713, some 9715], srcs := [PTX.Opnd.reg 9631] } } :=
  codeSlice_at shardCode_ok (i := 454) (by kernel_rfl)

theorem code_2503 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2503]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9713], srcs := [PTX.Opnd.reg 9713, PTX.Opnd.imm 2048] } } :=
  codeSlice_at shardCode_ok (i := 455) (by kernel_rfl)

theorem code_2504 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2504]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 9714], srcs := [PTX.Opnd.reg 9712, PTX.Opnd.imm 1030] } } :=
  codeSlice_at shardCode_ok (i := 456) (by kernel_rfl)

theorem code_2505 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2505]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9631],
          srcs := [PTX.Opnd.reg 9713, PTX.Opnd.reg 9715] } } :=
  codeSlice_at shardCode_ok (i := 457) (by kernel_rfl)

theorem code_2506 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2506]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.pack, ty := PTX.DType.int (PTX.IType.b) 64, dsts := [some 9724],
          srcs := [PTX.Opnd.reg 9714, PTX.Opnd.reg 9716] } } :=
  codeSlice_at shardCode_ok (i := 458) (by kernel_rfl)

theorem code_2507 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2507]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 9710], srcs := [PTX.Opnd.reg 2601, PTX.Opnd.imm 0] } } :=
  codeSlice_at shardCode_ok (i := 459) (by kernel_rfl)

theorem code_2508 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2508]? = some
    { guard := some (9709, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9711,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9624), bdesc := PTX.Opnd.reg 9717,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 0, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 460) (by kernel_rfl)

theorem code_2509 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2509]? = some
    { guard := some (9709, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9711,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9625), bdesc := PTX.Opnd.reg 9718,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 461) (by kernel_rfl)

theorem code_2510 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2510]? = some
    { guard := some (9709, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9711,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9626), bdesc := PTX.Opnd.reg 9719,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 462) (by kernel_rfl)

theorem code_2511 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2511]? = some
    { guard := some (9709, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9711,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9627), bdesc := PTX.Opnd.reg 9720,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 463) (by kernel_rfl)

theorem code_2512 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2512]? = some
    { guard := some (9709, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9711,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9628), bdesc := PTX.Opnd.reg 9721,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 464) (by kernel_rfl)

theorem code_2513 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2513]? = some
    { guard := some (9709, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9711,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9629), bdesc := PTX.Opnd.reg 9722,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 465) (by kernel_rfl)

theorem code_2514 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2514]? = some
    { guard := some (9709, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9711,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9630), bdesc := PTX.Opnd.reg 9723,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 466) (by kernel_rfl)

theorem code_2515 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2515]? = some
    { guard := some (9709, false),
      op := PTX.Op.tcMma
        { group := PTX.CtaGroup.one, ws := false, kind := PTX.MmaKind.f16, d := 9711,
          a := PTX.TcMmaA.smem (PTX.Opnd.reg 9631), bdesc := PTX.Opnd.reg 9724,
          idesc := PTX.Opnd.reg 9632,
          mask := [PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0, PTX.Opnd.imm 0],
          enableD := PTX.Opnd.imm 1, zeroColumnMask := none, collectorA := PTX.MmaCollector.discard,
          collectorB := PTX.MmaCollector.discard, bBuffer := 0, ashift := false, sparse := none,
          scale := none, lut := none } } :=
  codeSlice_at shardCode_ok (i := 467) (by kernel_rfl)

theorem code_2516 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2516]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 2603, some 394], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 468) (by kernel_rfl)

theorem code_2517 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2517]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 395],
          srcs := [PTX.Opnd.reg 394] } } :=
  codeSlice_at shardCode_ok (i := 469) (by kernel_rfl)

theorem code_2518 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2518]? = some
    { guard := some (395, false), op := PTX.Op.bra 2520 false } :=
  codeSlice_at shardCode_ok (i := 470) (by kernel_rfl)

theorem code_2519 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2519]? = some
    { guard := none, op := PTX.Op.tcCommit (PTX.CtaGroup.one) 1190 0 none } :=
  codeSlice_at shardCode_ok (i := 471) (by kernel_rfl)

theorem code_2520 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2520]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 2604, some 396], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 472) (by kernel_rfl)

theorem code_2521 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2521]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 397],
          srcs := [PTX.Opnd.reg 396] } } :=
  codeSlice_at shardCode_ok (i := 473) (by kernel_rfl)

theorem code_2522 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2522]? = some
    { guard := some (397, false), op := PTX.Op.bra 2524 false } :=
  codeSlice_at shardCode_ok (i := 474) (by kernel_rfl)

theorem code_2523 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2523]? = some
    { guard := none, op := PTX.Op.tcCommit (PTX.CtaGroup.one) 1193 56 none } :=
  codeSlice_at shardCode_ok (i := 475) (by kernel_rfl)

theorem code_2524 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2524]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2605], srcs := [PTX.Opnd.reg 1192, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 476) (by kernel_rfl)

theorem code_2525 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2525]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.eq) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 398], srcs := [PTX.Opnd.reg 2605, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 477) (by kernel_rfl)

theorem code_2526 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2526]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7207],
          srcs := [PTX.Opnd.imm 0, PTX.Opnd.reg 2605, PTX.Opnd.reg 398] } } :=
  codeSlice_at shardCode_ok (i := 478) (by kernel_rfl)

theorem code_2527 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2527]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.selp, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2606],
          srcs := [PTX.Opnd.imm 1, PTX.Opnd.imm 0, PTX.Opnd.reg 398] } } :=
  codeSlice_at shardCode_ok (i := 479) (by kernel_rfl)

theorem code_2528 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2528]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7208], srcs := [PTX.Opnd.reg 2572, PTX.Opnd.reg 2606] } } :=
  codeSlice_at shardCode_ok (i := 480) (by kernel_rfl)

theorem code_2529 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2529]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.xor, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 7205], srcs := [PTX.Opnd.reg 7205, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 481) (by kernel_rfl)

theorem code_2530 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2530]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 7204], srcs := [PTX.Opnd.reg 7204, PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 482) (by kernel_rfl)

theorem code_2531 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2531]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.setp (PTX.Cmp.ne) none, ty := PTX.DType.int (PTX.IType.b) 32,
          sat := false, dsts := [some 399],
          srcs := [PTX.Opnd.reg 7204, PTX.Opnd.imm (-1)] } } :=
  codeSlice_at shardCode_ok (i := 483) (by kernel_rfl)

theorem code_2532 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2532]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 7206],
          srcs := [PTX.Opnd.imm 1] } } :=
  codeSlice_at shardCode_ok (i := 484) (by kernel_rfl)

theorem code_2533 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2533]? = some
    { guard := some (399, false), op := PTX.Op.bra 2291 false } :=
  codeSlice_at shardCode_ok (i := 485) (by kernel_rfl)

theorem code_2534 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2534]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 2607, some 400], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 486) (by kernel_rfl)

theorem code_2535 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2535]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 401],
          srcs := [PTX.Opnd.reg 400] } } :=
  codeSlice_at shardCode_ok (i := 487) (by kernel_rfl)

theorem code_2536 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2536]? = some
    { guard := some (401, false), op := PTX.Op.bra 2538 false } :=
  codeSlice_at shardCode_ok (i := 488) (by kernel_rfl)

theorem code_2537 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2537]? = some
    { guard := none, op := PTX.Op.tcCommit (PTX.CtaGroup.one) 2535 16 none } :=
  codeSlice_at shardCode_ok (i := 489) (by kernel_rfl)

theorem code_2538 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2538]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.elect, ty := none, dsts := [some 2608, some 402], srcs := [],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 490) (by kernel_rfl)

theorem code_2539 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2539]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.not, ty := PTX.DType.pred, sat := false, dsts := [some 403],
          srcs := [PTX.Opnd.reg 402] } } :=
  codeSlice_at shardCode_ok (i := 491) (by kernel_rfl)

theorem code_2540 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2540]? = some
    { guard := some (403, false), op := PTX.Op.bra 2542 false } :=
  codeSlice_at shardCode_ok (i := 492) (by kernel_rfl)

theorem code_2541 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2541]? = some
    { guard := none, op := PTX.Op.tcCommit (PTX.CtaGroup.one) 2535 24 none } :=
  codeSlice_at shardCode_ok (i := 493) (by kernel_rfl)

theorem code_2542 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2542]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2619], srcs := [PTX.Opnd.reg 7207, PTX.Opnd.imm 3] } } :=
  codeSlice_at shardCode_ok (i := 494) (by kernel_rfl)

theorem code_2543 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2543]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 1194], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 2619] } } :=
  codeSlice_at shardCode_ok (i := 495) (by kernel_rfl)

theorem code_2544 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2544]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2609], srcs := [PTX.Opnd.reg 1194, PTX.Opnd.imm 32] } } :=
  codeSlice_at shardCode_ok (i := 496) (by kernel_rfl)

theorem code_2545 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2545]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9725 2609 0 (PTX.Opnd.reg 7208) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 497) (by kernel_rfl)

theorem code_2546 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2546]? = some
    { guard := some (9725, false), op := PTX.Op.bra 2548 true } :=
  codeSlice_at shardCode_ok (i := 498) (by kernel_rfl)

theorem code_2547 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2547]? = some
    { guard := none, op := PTX.Op.bra 2545 true } :=
  codeSlice_at shardCode_ok (i := 499) (by kernel_rfl)

theorem code_2548 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2548]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9726 2610 0 (PTX.Opnd.reg 7205) true (PTX.MbarScope.cta) } :=
  codeSlice_at shardCode_ok (i := 500) (by kernel_rfl)

theorem code_2549 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2549]? = some
    { guard := some (9726, false), op := PTX.Op.bra 2551 true } :=
  codeSlice_at shardCode_ok (i := 501) (by kernel_rfl)

theorem code_2550 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2550]? = some
    { guard := none, op := PTX.Op.bra 2548 true } :=
  codeSlice_at shardCode_ok (i := 502) (by kernel_rfl)

theorem code_2551 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2551]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shl, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2620], srcs := [PTX.Opnd.reg 7207, PTX.Opnd.imm 15] } } :=
  codeSlice_at shardCode_ok (i := 503) (by kernel_rfl)

theorem code_2552 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2552]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2621], srcs := [PTX.Opnd.reg 2535, PTX.Opnd.reg 2620] } } :=
  codeSlice_at shardCode_ok (i := 504) (by kernel_rfl)

theorem code_2553 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2553]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.add, ty := PTX.DType.int (PTX.IType.s) 32, sat := false,
          dsts := [some 2622], srcs := [PTX.Opnd.reg 2621, PTX.Opnd.imm 68608] } } :=
  codeSlice_at shardCode_ok (i := 505) (by kernel_rfl)

theorem code_2554 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2554]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.shr, ty := PTX.DType.int (PTX.IType.u) 32, sat := false,
          dsts := [some 2623], srcs := [PTX.Opnd.reg 2622, PTX.Opnd.imm 4] } } :=
  codeSlice_at shardCode_ok (i := 506) (by kernel_rfl)

theorem code_2555 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2555]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.and, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2624], srcs := [PTX.Opnd.reg 2623, PTX.Opnd.imm 16320] } } :=
  codeSlice_at shardCode_ok (i := 507) (by kernel_rfl)

theorem code_2556 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2556]? = some
    { guard := none,
      op := PTX.Op.int
        { op := PTX.IntOp.or, ty := PTX.DType.int (PTX.IType.b) 32, sat := false,
          dsts := [some 2625], srcs := [PTX.Opnd.reg 2624, PTX.Opnd.imm 67108864] } } :=
  codeSlice_at shardCode_ok (i := 508) (by kernel_rfl)

theorem code_2557 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2557]? = some
    { guard := none,
      op := PTX.Op.move
        { kind := PTX.MoveKind.scalar, ty := PTX.DType.int (PTX.IType.b) 32, dsts := [some 2626],
          srcs := [PTX.Opnd.imm 64] } } :=
  codeSlice_at shardCode_ok (i := 509) (by kernel_rfl)

theorem code_2558 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2558]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2611], srcs := [PTX.Opnd.reg 2626, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 510) (by kernel_rfl)

theorem code_2559 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2559]? = some
    { guard := none,
      op := PTX.Op.warp
        { kind := PTX.WarpKind.shfl (PTX.ShflMode.idx), ty := some (PTX.DType.int (PTX.IType.b) 32),
          dsts := [some 2612], srcs := [PTX.Opnd.reg 2625, PTX.Opnd.imm 0, PTX.Opnd.imm 31],
          mask := some (PTX.Opnd.imm (-1)) } } :=
  codeSlice_at shardCode_ok (i := 511) (by kernel_rfl)

end PTX.Kernels.TmlFa4Fwd.Flow

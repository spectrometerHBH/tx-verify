-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Data.Decoded
import Kernels.TmlFa4Fwd.Proof.Cert.Code0
import Kernels.TmlFa4Fwd.Proof.Cert.Code3
import Kernels.TmlFa4Fwd.Proof.Cert.Code4
import Kernels.TmlFa4Fwd.Proof.Cert.Code5
import Kernels.TmlFa4Fwd.Proof.Cert.Code6
import Kernels.TmlFa4Fwd.Proof.Cert.Code15

public section

set_option linter.style.longLine false

namespace PTX.Kernels.TmlFa4Fwd.Proof.SiteCode
open PTX

theorem code_173 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[173]? = some
    { guard := none, op := PTX.Op.barSync (PTX.Opnd.imm 0) true } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_173

theorem code_179 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[179]? = some
    { guard := none, op := PTX.Op.setMaxReg false 80 } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_179

theorem code_1907 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1907]? = some
    { guard := none, op := PTX.Op.setMaxReg false 80 } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_1907

theorem code_1909 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1909]? = some
    { guard := none, op := PTX.Op.tcAlloc (PTX.CtaGroup.one) 2535 312 (PTX.Opnd.reg 2451) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_1909

theorem code_2766 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2766]? = some
    { guard := none,
      op := PTX.Op.tcDealloc (PTX.CtaGroup.one) (PTX.Opnd.reg 1179) (PTX.Opnd.reg 2682) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_2766

theorem code_2769 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2769]? = some
    { guard := none, op := PTX.Op.setMaxReg false 80 } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_2769

theorem code_2958 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2958]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9748 2390 0 (PTX.Opnd.reg 7229) true (PTX.MbarScope.cta) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_2958

theorem code_2972 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2972]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9749 2391 0 (PTX.Opnd.reg 7229) true (PTX.MbarScope.cta) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_2972

theorem code_3102 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[3102]? = some
    { guard := none, op := PTX.Op.setMaxReg true 184 } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_3102

theorem code_7746 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[7746]? = some
    { guard := none, op := PTX.Op.setMaxReg false 64 } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_7746

theorem code_50 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[50]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 0 (PTX.Opnd.reg 1675) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_50

theorem code_51 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[51]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 8 (PTX.Opnd.reg 1675) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_51

theorem code_60 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[60]? = some
    { guard := none, op := PTX.Op.mbarInit 1064 0 (PTX.Opnd.reg 1677) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_60

theorem code_61 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[61]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 24 (PTX.Opnd.reg 1677) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_61

theorem code_66 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[66]? = some
    { guard := none, op := PTX.Op.mbarInit 1063 0 (PTX.Opnd.reg 1679) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_66

theorem code_67 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[67]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 40 (PTX.Opnd.reg 1679) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_67

theorem code_68 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[68]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 48 (PTX.Opnd.reg 1679) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_68

theorem code_77 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[77]? = some
    { guard := none, op := PTX.Op.mbarInit 1066 0 (PTX.Opnd.reg 1681) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_77

theorem code_78 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[78]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 64 (PTX.Opnd.reg 1681) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_78

theorem code_79 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[79]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 72 (PTX.Opnd.reg 1681) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_79

theorem code_84 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[84]? = some
    { guard := none, op := PTX.Op.mbarInit 1065 0 (PTX.Opnd.reg 1683) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_84

theorem code_85 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[85]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 88 (PTX.Opnd.reg 1683) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_85

theorem code_94 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[94]? = some
    { guard := none, op := PTX.Op.mbarInit 1068 0 (PTX.Opnd.reg 1685) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_94

theorem code_95 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[95]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 104 (PTX.Opnd.reg 1685) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_95

theorem code_100 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[100]? = some
    { guard := none, op := PTX.Op.mbarInit 1067 0 (PTX.Opnd.reg 1687) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_100

theorem code_101 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[101]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 120 (PTX.Opnd.reg 1687) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_101

theorem code_109 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[109]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 128 (PTX.Opnd.reg 1689) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_109

theorem code_110 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[110]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 136 (PTX.Opnd.reg 1689) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_110

theorem code_115 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[115]? = some
    { guard := none, op := PTX.Op.mbarInit 6495 0 (PTX.Opnd.reg 1691) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_115

theorem code_116 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[116]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 152 (PTX.Opnd.reg 1691) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_116

theorem code_123 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[123]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 160 (PTX.Opnd.reg 1693) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_123

theorem code_124 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[124]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 168 (PTX.Opnd.reg 1693) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_124

theorem code_129 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[129]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 176 (PTX.Opnd.reg 1695) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_129

theorem code_130 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[130]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 184 (PTX.Opnd.reg 1695) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_130

theorem code_139 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[139]? = some
    { guard := none, op := PTX.Op.mbarInit 1069 0 (PTX.Opnd.reg 1697) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_139

theorem code_140 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[140]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 200 (PTX.Opnd.reg 1697) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_140

theorem code_145 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[145]? = some
    { guard := none, op := PTX.Op.mbarInit 2390 0 (PTX.Opnd.reg 1699) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_145

theorem code_146 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[146]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 216 (PTX.Opnd.reg 1699) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_146

theorem code_155 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[155]? = some
    { guard := none, op := PTX.Op.mbarInit 6497 0 (PTX.Opnd.reg 1701) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_155

theorem code_156 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[156]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 232 (PTX.Opnd.reg 1701) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_156

theorem code_161 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[161]? = some
    { guard := none, op := PTX.Op.mbarInit 1070 0 (PTX.Opnd.reg 1703) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_161

theorem code_162 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[162]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 328 (PTX.Opnd.reg 1703) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_162

theorem code_170 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[170]? = some
    { guard := none, op := PTX.Op.mbarInit 1071 0 (PTX.Opnd.reg 1705) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_170

theorem code_171 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[171]? = some
    { guard := none, op := PTX.Op.mbarInit 2535 344 (PTX.Opnd.reg 1705) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_171

theorem code_2141 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2141]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9634 2535 0 (PTX.Opnd.reg 2536) true (PTX.MbarScope.cta) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_2141

theorem code_2145 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2145]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9635 2537 0 (PTX.Opnd.reg 2536) true (PTX.MbarScope.cta) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_2145

theorem code_2210 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2210]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9652 2562 0 (PTX.Opnd.reg 2563) true (PTX.MbarScope.cta) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_2210

theorem code_2294 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2294]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9669 2568 0 (PTX.Opnd.reg 7208) true (PTX.MbarScope.cta) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_2294

theorem code_2297 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2297]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9670 2610 0 (PTX.Opnd.reg 7205) true (PTX.MbarScope.cta) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_2297

theorem code_2352 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2352]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9681 2571 0 (PTX.Opnd.reg 2572) true (PTX.MbarScope.cta) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_2352

theorem code_2419 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2419]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9698 2615 0 (PTX.Opnd.reg 7205) true (PTX.MbarScope.cta) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_2419

theorem code_2545 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2545]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9725 2609 0 (PTX.Opnd.reg 7208) true (PTX.MbarScope.cta) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_2545

theorem code_2548 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2548]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9726 2610 0 (PTX.Opnd.reg 7205) true (PTX.MbarScope.cta) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_2548

theorem code_2595 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2595]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9737 2615 0 (PTX.Opnd.reg 7205) true (PTX.MbarScope.cta) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_2595

theorem code_2335 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2335]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9680 2614 0 (PTX.Opnd.reg 7205) true (PTX.MbarScope.cta) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_2335

theorem code_2450 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2450]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9708 2618 0 (PTX.Opnd.reg 7205) true (PTX.MbarScope.cta) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_2450

theorem code_2586 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2586]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9736 2614 0 (PTX.Opnd.reg 7205) true (PTX.MbarScope.cta) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_2586

theorem code_2626 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2626]? = some
    { guard := none,
      op := PTX.Op.mbarWait 9747 2618 0 (PTX.Opnd.reg 7205) true (PTX.MbarScope.cta) } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_2626

theorem code_1911 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1911]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.shared (PTX.SharedWindow.cta)),
          sem := PTX.Sem.weak, scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1,
          ext := PTX.MemExt.same, nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 2535 32, off := 312 }, dsts := [some 1179], srcs := [],
          mmio := false } } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_1911

theorem code_1940 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1940]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7877 64, off := 0 }, dsts := [some 7193], srcs := [],
          mmio := false } } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_1940

theorem code_1999 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[1999]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7879 64, off := 0 }, dsts := [some 7195], srcs := [],
          mmio := false } } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_1999

theorem code_2653 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2653]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7884 64, off := 0 }, dsts := [some 7209], srcs := [],
          mmio := false } } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_2653

theorem code_2707 : PTX.Kernels.TmlFa4Fwd.Decoded.kernel.code[2707]? = some
    { guard := none,
      op := PTX.Op.mem
        { kind := PTX.MemKind.load, space := some (PTX.StateSpace.global), sem := PTX.Sem.weak,
          scope := none, elem := PTX.DType.int (PTX.IType.b) 32, vec := 1, ext := PTX.MemExt.same,
          nc := false, noftz := false,
          hints := { cop := none, l1 := none, l2 := none, prefetch := none, policy := none },
          addr := { base := PTX.AddrBase.reg 7886 64, off := 0 }, dsts := [some 7211], srcs := [],
          mmio := false } } :=
  PTX.Kernels.TmlFa4Fwd.Flow.code_2707

end PTX.Kernels.TmlFa4Fwd.Proof.SiteCode

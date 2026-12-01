-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.Thread_DataLib
public import Kernels.FlashKdaFwd.Proof.Ref.ConversionRuns
public import Kernels.FlashKdaFwd.Proof.Ref.ComputeHeadRuns
public import Kernels.FlashKdaFwd.Proof.Ref.ComputeTailRuns
public import Kernels.FlashKdaFwd.Proof.Ref.FirstCarryRuns
public import Kernels.FlashKdaFwd.Proof.Ref.TileCarryRuns
public import Kernels.FlashKdaFwd.Proof.Ref.FinalCarryRuns

section

/-! # Register transitions across the local instruction tails -/

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

/-- The local code from instruction 320, which evaluation does not run
(`ld.param.b32 %r1787, [PARAM13]`),
to the next cut points, from the file there (the site of `d` is carried along and
not read). -/
@[expose]
def tail_320 (L : Launch) (g : Nat) (d : D) : D :=
  -- 320: ld.param.b32 %r1787, [PARAM13]
  let r2093 : BitVec 64 := (r32 (paramBits L 13))
  -- 321: mov.b32 %r225, shared_mem
  let r531 : BitVec 64 := (sreg L.sharedBase)
  -- 322: add.s32 %r190, %r225, 98384
  let r496 : BitVec 64 := (addi r531 98384)
  -- 323: mov.b32 %r189, 1
  let r495 : BitVec 64 := (i32 1)
  ⟨.mbarInit 10, setW [(2093, r2093), (531, r531), (496, r496), (495, r495)] d.w, d.p, d.x⟩

/-- From the file at instruction 421
(`add.s64 %rd49, %rd48, %rd46`):
the data run from instruction 421 to 425, which continues under its condition,
then the local code from 426. -/
@[expose]
def tail_421 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r421_cond (valueOf d)) ⟨.load 21, d.w, d.p, valueEx d.x (Run.r421_facts1 (valueOf d))⟩

/-- From the file at instruction 420
(`cvta.shared.u64 %rd48, %rd47`):
the conversion, which continues under its condition,
then the local code from 421. -/
@[expose]
def tail_420 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  under (Rules.cvtaCond L g (valueOf d) 2293)
      (tail_421 L g ⟨d.site, d.w, d.p, valueEx d.x [(2294, Rules.cvtaVal L g (valueOf d) 2293)]⟩)

/-- From the file at instruction 438
(`add.s64 %rd55, %rd48, %rd54`):
the data run from instruction 438 to 442, which continues under its condition,
then the local code from 443. -/
@[expose]
def tail_438 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r438_cond (valueOf d)) ⟨.load 22, d.w, d.p, valueEx d.x (Run.r438_facts1 (valueOf d))⟩

/-- From the file at instruction 468
(`add.s64 %rd63, %rd62, %rd60`):
the data run from instruction 468 to 472, which continues under its condition,
then the local code from 473. -/
@[expose]
def tail_468 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r468_cond (valueOf d)) ⟨.load 23, d.w, d.p, valueEx d.x (Run.r468_facts1 (valueOf d))⟩

/-- From the file at instruction 467
(`cvta.shared.u64 %rd62, %rd61`):
the conversion, which continues under its condition,
then the local code from 468. -/
@[expose]
def tail_467 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  under (Rules.cvtaCond L g (valueOf d) 2307)
      (tail_468 L g ⟨d.site, d.w, d.p, valueEx d.x [(2308, Rules.cvtaVal L g (valueOf d) 2307)]⟩)

/-- From the file at instruction 485
(`add.s64 %rd69, %rd62, %rd68`):
the data run from instruction 485 to 489, which continues under its condition,
then the local code from 490. -/
@[expose]
def tail_485 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r485_cond (valueOf d)) ⟨.load 24, d.w, d.p, valueEx d.x (Run.r485_facts1 (valueOf d))⟩

/-- From the file at instruction 508
(`add.s64 %rd75, %rd62, %rd74`):
the data run from instruction 508 to 512, which continues under its condition,
then the local code from 513. -/
@[expose]
def tail_508 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r508_cond (valueOf d)) ⟨.load 25, d.w, d.p, valueEx d.x (Run.r508_facts1 (valueOf d))⟩

/-- From the file at instruction 525
(`add.s64 %rd81, %rd62, %rd80`):
the data run from instruction 525 to 529, which continues under its condition,
then the local code from 530. -/
@[expose]
def tail_525 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r525_cond (valueOf d)) ⟨.load 26, d.w, d.p, valueEx d.x (Run.r525_facts1 (valueOf d))⟩

/-- From the file at instruction 548
(`add.s64 %rd87, %rd62, %rd86`):
the data run from instruction 548 to 552, which continues under its condition,
then the local code from 553. -/
@[expose]
def tail_548 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r548_cond (valueOf d)) ⟨.load 27, d.w, d.p, valueEx d.x (Run.r548_facts1 (valueOf d))⟩

/-- From the file at instruction 565
(`add.s64 %rd93, %rd62, %rd92`):
the data run from instruction 565 to 569, which continues under its condition,
then the local code from 570. -/
@[expose]
def tail_565 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r565_cond (valueOf d)) ⟨.load 28, d.w, d.p, valueEx d.x (Run.r565_facts1 (valueOf d))⟩

/-- From the file at instruction 588
(`add.s64 %rd99, %rd62, %rd98`):
the data run from instruction 588 to 592, which continues under its condition,
then the local code from 593. -/
@[expose]
def tail_588 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r588_cond (valueOf d)) ⟨.load 29, d.w, d.p, valueEx d.x (Run.r588_facts1 (valueOf d))⟩

/-- From the file at instruction 605
(`add.s64 %rd105, %rd62, %rd104`):
the data run from instruction 605 to 609, which continues under its condition,
then the local code from 610. -/
@[expose]
def tail_605 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r605_cond (valueOf d)) ⟨.load 30, d.w, d.p, valueEx d.x (Run.r605_facts1 (valueOf d))⟩

/-- From the file at instruction 761
(`add.s64 %rd113, %rd4, 32768`):
the data run from instruction 761 to 764, which continues under its condition,
then the local code from 765. -/
@[expose]
def tail_761 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r761_cond (valueOf d)) ⟨.load 31, d.w, d.p, valueEx d.x (Run.r761_facts1 (valueOf d))⟩

/-- The local code from instruction 760, where the data run before it ends
(`bra $L__BB3_29`),
to the next cut points, from the file there (the site of `d` is carried along and
not read). -/
@[expose]
def tail_760 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  if (d.p 30) then
    some (some ⟨.fenceProxy 1, d.w, d.p, d.x⟩)
  else
    tail_761 L g ⟨d.site, d.w, d.p, d.x⟩

/-- From the file at instruction 633
(`mov.b32 %r1813, %r1812`):
the data run from instruction 633 to 759, which continues under its condition,
then the local code from 760. -/
@[expose]
def tail_633 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  under (Run.r633_cond (valueOf d))
      (tail_760 L g ⟨d.site, d.w, d.p, valueEx d.x (Run.r633_facts8 (valueOf d))⟩)

/-- The local code from instruction 632, where the data run before it ends
(`mov.b32 %r1812, 0f00000000`),
to the next cut points, from the file there (the site of `d` is carried along and
not read). -/
@[expose]
def tail_632 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_633 L g ⟨d.site, d.w, d.p, valueEx d.x [(2118, (.bits 32 (BitVec.ofNat 64 0)))]⟩

/-- From the file at instruction 631
(`add.s64 %rd4, %rd112, %rd110`):
the data run from instruction 631 to 631, which continues under its condition,
then the local code from 632. -/
@[expose]
def tail_631 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  under (Run.r631_cond (valueOf d))
      (tail_632 L g ⟨d.site, d.w, d.p, valueEx d.x (Run.r631_facts1 (valueOf d))⟩)

/-- From the file at instruction 630
(`cvta.shared.u64 %rd112, %rd111`):
the conversion, which continues under its condition,
then the local code from 631. -/
@[expose]
def tail_630 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  under (Rules.cvtaCond L g (valueOf d) 2357)
      (tail_631 L g ⟨d.site, d.w, d.p, valueEx d.x [(2358, Rules.cvtaVal L g (valueOf d) 2357)]⟩)

/-- The local code from instruction 1436, which evaluation does not run
(`ld.param.b32 %r1784, [PARAM12]`),
to the next cut points, from the file there (the site of `d` is carried along and
not read). -/
@[expose]
def tail_1436 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1436: ld.param.b32 %r1784, [PARAM12]
  let r2090 : BitVec 64 := (r32 (paramBits L 12))
  -- 1437: mov.b32 %r1796, %r1797
  let r2102 : BitVec 64 := (d.w 2103)
  -- 1438: shl.b32 %r366, %r1799, 3
  let r672 : BitVec 64 := (shl (d.w 2105) 3)
  -- 1439: mov.b32 %r367, shared_mem
  let r673 : BitVec 64 := (sreg L.sharedBase)
  -- 1440: add.s32 %r368, %r367, %r366
  let r674 : BitVec 64 := (add32 r673 r672)
  -- 1441: add.s32 %r364, %r368, 98328
  let r670 : BitVec 64 := (addi r674 98328)
  -- 1442: mov.b32 %r365, 10000000
  let r671 : BitVec 64 := (i32 10000000)
  ⟨.mbarWait 1, setW [(2090, r2090), (2102, r2102), (672, r672), (670, r670), (671, r671)] d.w, d.p,
      d.x⟩

/-- The local code from instruction 1412, which evaluation does not run
(`ld.param.b32 %r1790, [PARAM16]`),
to the next cut points, from the file there (the site of `d` is carried along and
not read). -/
@[expose]
def tail_1412 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1412: ld.param.b32 %r1790, [PARAM16]
  let r2096 : BitVec 64 := (r32 (paramBits L 16))
  -- 1413: ld.param.b32 %r15, [%rd5+128]
  let r321 : BitVec 64 := (objField L 0)
  -- 1414: or.pred %p1, %p85, %p86
  let p1 : Bool := ((d.p 85) || (d.p 86))
  -- 1415: mov.u32 %r361, %tid.x
  let r667 : BitVec 64 := (sreg ((L.tidOf g).get .x))
  -- 1416: and.b32 %r362, %r361, 31
  let r668 : BitVec 64 := (andi r667 31)
  -- 1417: setp.eq.b32 %p35, %r362, 0
  let p35 : Bool := (scmpi .eq .b r668 0)
  -- 1418: or.pred %p2, %p35, %p88
  let p2 : Bool := (p35 || (d.p 88))
  -- 1419: mov.u32 %r363, %ctaid.y
  let r669 : BitVec 64 := (sreg ((L.ctaidOf (g / L.block)).get .y))
  -- 1420: mad.lo.s32 %r16, %r1790, %r363, %r1793
  let r322 : BitVec 64 := (mad32 r2096 r669 (d.w 2099))
  -- 1429: setp.lt.u32 %p36, %r8, 17
  let p36 : Bool := (scmpi .lt .u (d.w 314) 17)
  -- 1430: mov.b32 %r1798, 1
  let r2104 : BitVec 64 := (i32 1)
  -- 1431: mov.b32 %r1797, 0
  let r2103 : BitVec 64 := (i32 0)
  -- 1432: mov.b32 %r1799, %r1797
  let r2105 : BitVec 64 := r2103
  if p36 then
    -- 1864: shl.b32 %r619, %r1799, 3
    let r925 : BitVec 64 := (shl r2105 3)
    -- 1865: mov.b32 %r620, shared_mem
    let r926 : BitVec 64 := (sreg L.sharedBase)
    -- 1866: add.s32 %r621, %r620, %r619
    let r927 : BitVec 64 := (add32 r926 r925)
    -- 1867: add.s32 %r617, %r621, 98328
    let r923 : BitVec 64 := (addi r927 98328)
    -- 1868: mov.b32 %r618, 10000000
    let r924 : BitVec 64 := (i32 10000000)
    ⟨.mbarWait 3, setW [(321, r321), (322, r322), (2104, r2104), (2103, r2103), (2105, r2105), (925,
            r925), (923, r923), (924, r924)] d.w, setP [(1, p1), (2, p2)] d.p, d.x⟩
  else
    -- 1434: mov.b32 %r1798, 1
    let r2104 : BitVec 64 := (i32 1)
    -- 1435: mov.b32 %r1797, 0
    let r2103 : BitVec 64 := (i32 0)
    tail_1436 L g ⟨d.site, setW [(321, r321), (322, r322), (2105, r2105), (2104, r2104), (2103,
            r2103)] d.w, setP [(1, p1), (2, p2)] d.p, d.x⟩

/-- The local code from instruction 1883, which evaluation does not run
(`ld.param.b32 %r1785, [PARAM12]`),
to the next cut points, from the file there (the site of `d` is carried along and
not read). -/
@[expose]
def tail_1883 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1883: ld.param.b32 %r1785, [PARAM12]
  let r2091 : BitVec 64 := (r32 (paramBits L 12))
  -- 1884: add.s32 %r664, %r16, %r1797
  let r970 : BitVec 64 := (add32 (d.w 322) (d.w 2103))
  -- 1885: shl.b32 %r732, %r1797, 4
  let r1038 : BitVec 64 := (shl (d.w 2103) 4)
  -- 1886: cvt.u32.u64 %r733, %rd2
  let r1039 : BitVec 64 := (low32 (d.w 2248))
  -- 1887: add.s32 %r629, %r732, %r733
  let r935 : BitVec 64 := (add32 r1038 r1039)
  -- 1888: shl.b32 %r734, %r1799, 3
  let r1040 : BitVec 64 := (shl (d.w 2105) 3)
  -- 1889: mov.b32 %r735, shared_mem
  let r1041 : BitVec 64 := (sreg L.sharedBase)
  -- 1890: add.s32 %r736, %r735, %r734
  let r1042 : BitVec 64 := (add32 r1041 r1040)
  -- 1891: mad.lo.s32 %r737, %r1799, 18040, %r736
  let r1043 : BitVec 64 := (mad32 (d.w 2105) (i32 18040) r1042)
  -- 1892: add.s32 %r626, %r737, 32768
  let r932 : BitVec 64 := (addi r1043 32768)
  -- 1893: add.s32 %r627, %r736, 98304
  let r933 : BitVec 64 := (addi r1042 98304)
  -- 1894: mov.u32 %r632, %ctaid.y
  let r938 : BitVec 64 := (sreg ((L.ctaidOf (g / L.block)).get .y))
  -- 1895: mov.b32 %r628, 0
  let r934 : BitVec 64 := (i32 0)
  -- 1896: mov.b64 %rd628, 1152921504606846976
  let r2874 : BitVec 64 := (i64 1152921504606846976)
  ⟨.tensorCopy 156, setW [(2091, r2091), (970, r970), (935, r935), (1043, r1043), (932, r932), (933,
          r933), (938, r938), (934, r934), (2874, r2874)] d.w, d.p, d.x⟩

/-- The local code from instruction 2117, which evaluation does not run
(`ld.param.b32 %r1786, [PARAM12]`),
to the next cut points, from the file there (the site of `d` is carried along and
not read). -/
@[expose]
def tail_2117 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2117: ld.param.b32 %r1786, [PARAM12]
  let r2092 : BitVec 64 := (r32 (paramBits L 12))
  -- 2118: mov.u32 %r837, %ctaid.y
  let r1143 : BitVec 64 := (sreg ((L.ctaidOf (g / L.block)).get .y))
  -- 2119: cvt.u32.u64 %r838, %rd2
  let r1144 : BitVec 64 := (low32 (d.w 2248))
  -- 2120: mad.lo.s32 %r839, %r1786, %r837, %r838
  let r1145 : BitVec 64 := (mad32 r2092 r1143 r1144)
  -- 2121: and.b32 %r840, %r839, 7
  let r1146 : BitVec 64 := (andi r1145 7)
  -- 2122: shr.u32 %r841, %r18, 2
  let r1147 : BitVec 64 := (shru (d.w 324) 2)
  -- 2123: and.b32 %r842, %r841, 7
  let r1148 : BitVec 64 := (andi r1147 7)
  -- 2124: add.s32 %r19, %r840, %r842
  let r325 : BitVec 64 := (add32 r1146 r1148)
  -- 2125: or.pred %p3, %p84, %p85
  let p3 : Bool := ((d.p 84) || (d.p 85))
  -- 2126: max.s32 %r843, %r9, 1
  let r1149 : BitVec 64 := (max32 (d.w 315) (i32 1))
  -- 2127: neg.s32 %r1800, %r843
  let r2106 : BitVec 64 := (neg32 r1149)
  -- 2128: mov.b32 %r1803, 1
  let r2109 : BitVec 64 := (i32 1)
  -- 2129: mov.b32 %r1801, 0
  let r2107 : BitVec 64 := (i32 0)
  -- 2130: not.pred %p71, %p83
  let p71 : Bool := (!(d.p 83))
  -- 2131: shl.b32 %r1641, %r19, 1
  let r1947 : BitVec 64 := (shl r325 1)
  -- 2132: not.pred %p73, %p3
  let p73 : Bool := (!p3)
  -- 2133: mov.b32 %r1802, %r1801
  let r2108 : BitVec 64 := r2107
  -- 2134: mov.b32 %r1804, %r1801
  let r2110 : BitVec 64 := r2107
  -- 2135: mov.u32 %r844, %tid.x
  let r1150 : BitVec 64 := (sreg ((L.tidOf g).get .x))
  -- 2136: setp.lt.u32 %p70, %r844, 128
  let p70 : Bool := (scmpi .lt .u r1150 128)
  if p70 then
    -- 2139: shl.b32 %r847, %r1804, 3
    let r1153 : BitVec 64 := (shl r2110 3)
    -- 2140: mov.b32 %r848, shared_mem
    let r1154 : BitVec 64 := (sreg L.sharedBase)
    -- 2141: add.s32 %r849, %r848, %r847
    let r1155 : BitVec 64 := (add32 r1154 r1153)
    -- 2142: add.s32 %r845, %r849, 98368
    let r1151 : BitVec 64 := (addi r1155 98368)
    -- 2143: mov.b32 %r846, 10000000
    let r1152 : BitVec 64 := (i32 10000000)
    ⟨.mbarWait 7, setW [(2106, r2106), (2109, r2109), (2107, r2107), (1947, r1947), (2108, r2108),
          (2110, r2110), (1151, r1151), (1152, r1152)] d.w, setP [(71, p71), (73, p73)] d.p, d.x⟩
  else
    ⟨.trap 7, d.w, d.p, d.x⟩

/-- The local code from instruction 2927, which evaluation does not run
(`mapa.shared::cluster.u32 remAddr32, %r1728, %r1729`),
to the next cut points, from the file there (the site of `d` is carried along and
not read). -/
@[expose]
def tail_2927 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  -- 2927: mapa.shared::cluster.u32 remAddr32, %r1728, %r1729
  mapaThen L g (d.w 2034) (d.w 2035) fun peer =>
  some (some ⟨.mbarArrive 5, d.w, d.p, valueEx d.x [(3434, (mapaVal L g peer))]⟩)

/-- The local code from instruction 2949, which evaluation does not run
(`ld.param.b32 %r762, [%rd15+128]`),
to the next cut points, from the file there (the site of `d` is carried along and
not read). -/
@[expose]
def tail_2949 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2949: ld.param.b32 %r762, [%rd15+128]
  let r1068 : BitVec 64 := (objField L 10)
  -- 2950: shl.b32 %r779, %r762, 3
  let r1085 : BitVec 64 := (shl r1068 3)
  -- 2952: max.s32 %r20, %r9, 1
  let r326 : BitVec 64 := (max32 (d.w 315) (i32 1))
  -- 2953: shl.b32 %r782, %r762, 4
  let r1088 : BitVec 64 := (shl r1068 4)
  -- 2954: mul.lo.s32 %r784, %r762, 24
  let r1090 : BitVec 64 := (mul32 r1068 (i32 24))
  -- 2955: shl.b32 %r786, %r762, 5
  let r1092 : BitVec 64 := (shl r1068 5)
  -- 2956: mul.lo.s32 %r788, %r762, 40
  let r1094 : BitVec 64 := (mul32 r1068 (i32 40))
  -- 2957: mul.lo.s32 %r790, %r762, 48
  let r1096 : BitVec 64 := (mul32 r1068 (i32 48))
  -- 2958: mul.lo.s32 %r792, %r762, 56
  let r1098 : BitVec 64 := (mul32 r1068 (i32 56))
  -- 2959: shl.b32 %r794, %r762, 6
  let r1100 : BitVec 64 := (shl r1068 6)
  -- 2960: mul.lo.s32 %r796, %r762, 72
  let r1102 : BitVec 64 := (mul32 r1068 (i32 72))
  -- 2961: mul.lo.s32 %r798, %r762, 80
  let r1104 : BitVec 64 := (mul32 r1068 (i32 80))
  -- 2962: mul.lo.s32 %r800, %r762, 88
  let r1106 : BitVec 64 := (mul32 r1068 (i32 88))
  -- 2963: mul.lo.s32 %r802, %r762, 96
  let r1108 : BitVec 64 := (mul32 r1068 (i32 96))
  -- 2964: mul.lo.s32 %r804, %r762, 104
  let r1110 : BitVec 64 := (mul32 r1068 (i32 104))
  -- 2965: mul.lo.s32 %r806, %r762, 112
  let r1112 : BitVec 64 := (mul32 r1068 (i32 112))
  -- 2966: mul.lo.s32 %r808, %r762, 120
  let r1114 : BitVec 64 := (mul32 r1068 (i32 120))
  -- 2967: mov.b32 %r1806, 0
  let r2112 : BitVec 64 := (i32 0)
  -- 2968: mov.b32 %r1805, %r8
  let r2111 : BitVec 64 := (d.w 314)
  -- 2969: mov.b32 %r1807, %r1806
  let r2113 : BitVec 64 := r2112
  -- 2970: mov.b32 %r1808, %r1806
  let r2114 : BitVec 64 := r2112
  -- 2971: mov.u32 %r763, %tid.x
  let r1069 : BitVec 64 := (sreg ((L.tidOf g).get .x))
  -- 2972: setp.lt.u32 %p55, %r763, 128
  let p55 : Bool := (scmpi .lt .u r1069 128)
  -- 2973: setp.lt.u32 %p56, %r763, 160
  let p56 : Bool := (scmpi .lt .u r1069 160)
  -- 2974: selp.b32 %r764, 1, 2, %p56
  let r1070 : BitVec 64 := (sel p56 (i32 1) (i32 2))
  -- 2975: selp.b32 %r765, 0, %r764, %p55
  let r1071 : BitVec 64 := (sel p55 (i32 0) r1070)
  -- 2976: setp.eq.b32 %p57, %r765, 2
  let p57 : Bool := (scmpi .eq .b r1071 2)
  -- 2977: selp.b32 %r766, 2, 0, %p57
  let r1072 : BitVec 64 := (sel p57 (i32 2) (i32 0))
  -- 2978: selp.b32 %r767, 1, %r766, %p55
  let r1073 : BitVec 64 := (sel p55 (i32 1) r1072)
  -- 2979: setp.gt.u32 %p58, %r767, 1
  let p58 : Bool := (scmpi .gt .u r1073 1)
  if p58 then
    -- 2982: shl.b32 %r770, %r1808, 3
    let r1076 : BitVec 64 := (shl r2114 3)
    -- 2983: mov.b32 %r771, shared_mem
    let r1077 : BitVec 64 := (sreg L.sharedBase)
    -- 2984: add.s32 %r772, %r771, %r770
    let r1078 : BitVec 64 := (add32 r1077 r1076)
    -- 2985: add.s32 %r768, %r772, 98352
    let r1074 : BitVec 64 := (addi r1078 98352)
    -- 2986: mov.b32 %r769, 10000000
    let r1075 : BitVec 64 := (i32 10000000)
    ⟨.mbarWait 9, setW [(1085, r1085), (326, r326), (1088, r1088), (1090, r1090), (1092, r1092), (
            1094, r1094), (1096, r1096), (1098, r1098), (1100, r1100), (1102, r1102), (1104, r1104),
          (1106, r1106), (1108, r1108), (1110, r1110), (1112, r1112), (1114, r1114), (2112, r2112),
          (2111, r2111), (2113, r2113), (2114, r2114), (1076, r1076), (1074, r1074), (1075, r1075)]
        d.w, d.p, d.x⟩
  else
    ⟨.trap 12, d.w, d.p, d.x⟩

/-- The local code from instruction 2997, which evaluation does not run
(`ld.param.b32 %r1788, [PARAM13]`),
to the next cut points, from the file there (the site of `d` is carried along and
not read). -/
@[expose]
def tail_2997 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2997: ld.param.b32 %r1788, [PARAM13]
  let r2094 : BitVec 64 := (r32 (paramBits L 13))
  -- 2998: ld.param.b64 %rd1165, [PARAM11]
  let r3411 : BitVec 64 := (r64 (paramBits L 11))
  -- 2999: cvt.u64.u32 %rd637, %r1809
  let r2883 : BitVec 64 := (zext (d.w 2115))
  -- 3000: shl.b32 %r813, %r1806, 4
  let r1119 : BitVec 64 := (shl (d.w 2112) 4)
  -- 3001: cvt.u64.u32 %rd638, %r813
  let r2884 : BitVec 64 := (zext r1119)
  -- 3002: add.s64 %rd639, %rd2, %rd638
  let r2885 : BitVec 64 := (add64 (d.w 2248) r2884)
  -- 3003: add.s64 %rd640, %rd639, %rd637
  let r2886 : BitVec 64 := (add64 r2885 r2883)
  -- 3004: shl.b32 %r814, %r1809, 4
  let r1120 : BitVec 64 := (shl (d.w 2115) 4)
  -- 3005: shl.b32 %r815, %r1808, 12
  let r1121 : BitVec 64 := (shl (d.w 2114) 12)
  -- 3006: mov.b32 %r816, shared_mem
  let r1122 : BitVec 64 := (sreg L.sharedBase)
  -- 3007: add.s32 %r817, %r816, %r815
  let r1123 : BitVec 64 := (add32 r1122 r1121)
  -- 3008: add.s32 %r818, %r817, %r814
  let r1124 : BitVec 64 := (add32 r1123 r1120)
  -- 3009: add.s32 %r1810, %r818, 86912
  let r2116 : BitVec 64 := (addi r1124 86912)
  -- 3010: cvt.s64.s32 %rd641, %r1788
  let r2887 : BitVec 64 := (sext r2094)
  -- 3011: mul.lo.s64 %rd642, %rd641, %rd640
  let r2888 : BitVec 64 := (mul64 r2887 r2886)
  -- 3012: shl.b64 %rd643, %rd642, 8
  let r2889 : BitVec 64 := (shl64 r2888 8)
  -- 3013: cvta.to.global.u64 %rd644, %rd1165
  let r2890 : BitVec 64 := (r64 r3411)
  -- 3014: mov.u32 %r819, %ctaid.y
  let r1125 : BitVec 64 := (sreg ((L.ctaidOf (g / L.block)).get .y))
  -- 3015: mul.wide.u32 %rd645, %r819, 256
  let r2891 : BitVec 64 := (mulWide .u r1125 256)
  -- 3016: add.s64 %rd646, %rd645, %rd644
  let r2892 : BitVec 64 := (add64 r2891 r2890)
  -- 3017: add.s64 %rd647, %rd646, %rd643
  let r2893 : BitVec 64 := (add64 r2892 r2889)
  -- 3018: add.s64 %rd1168, %rd647, 8
  let r3414 : BitVec 64 := (addi64 r2893 8)
  -- 3019: mov.b32 %r1811, 0
  let r2117 : BitVec 64 := (i32 0)
  ⟨.load 177, setW [(2116, r2116), (3414, r3414), (2117, r2117)] d.w, d.p, d.x⟩

/-- The local code from instruction 3100, which evaluation does not run
(`mapa.shared::cluster.u32 remAddr32, %r831, %r46`),
to the next cut points, from the file there (the site of `d` is carried along and
not read). -/
@[expose]
def tail_3100 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  -- 3100: mapa.shared::cluster.u32 remAddr32, %r831, %r46
  mapaThen L g (d.w 1137) (d.w 352) fun peer =>
  some (some ⟨.mbarArrive 6, d.w, d.p, valueEx d.x [(3436, (mapaVal L g peer))]⟩)

/-- From the file at instruction 3127
(`add.s64 %rd651, %rd650, %rd648`):
the data run from instruction 3127 to 3131, which continues under its condition,
then the local code from 3132. -/
@[expose]
def tail_3127 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3127_cond (valueOf d)) ⟨.store 18, d.w, d.p, valueEx d.x
      (Run.r3127_facts1 (valueOf d))⟩

/-- From the file at instruction 3126
(`cvta.shared.u64 %rd650, %rd649`):
the conversion, which continues under its condition,
then the local code from 3127. -/
@[expose]
def tail_3126 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  under (Rules.cvtaCond L g (valueOf d) 2895)
      (tail_3127 L g ⟨d.site, d.w, d.p, valueEx d.x [(2896, Rules.cvtaVal L g (valueOf d) 2895)]⟩)

/-- From the file at instruction 3133
(`add.s64 %rd656, %rd651, 32800`):
the data run from instruction 3133 to 3136, which continues under its condition,
then the local code from 3137. -/
@[expose]
def tail_3133 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3133_cond (valueOf d)) ⟨.store 19, d.w, d.p, valueEx d.x
      (Run.r3133_facts1 (valueOf d))⟩

/-- From the file at instruction 3138
(`add.s64 %rd660, %rd651, 36864`):
the data run from instruction 3138 to 3141, which continues under its condition,
then the local code from 3142. -/
@[expose]
def tail_3138 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3138_cond (valueOf d)) ⟨.store 20, d.w, d.p, valueEx d.x
      (Run.r3138_facts1 (valueOf d))⟩

/-- From the file at instruction 3143
(`add.s64 %rd664, %rd651, 36896`):
the data run from instruction 3143 to 3146, which continues under its condition,
then the local code from 3147. -/
@[expose]
def tail_3143 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3143_cond (valueOf d)) ⟨.store 21, d.w, d.p, valueEx d.x
      (Run.r3143_facts1 (valueOf d))⟩

/-- From the file at instruction 3148
(`add.s64 %rd668, %rd651, 33024`):
the data run from instruction 3148 to 3151, which continues under its condition,
then the local code from 3152. -/
@[expose]
def tail_3148 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3148_cond (valueOf d)) ⟨.store 22, d.w, d.p, valueEx d.x
      (Run.r3148_facts1 (valueOf d))⟩

/-- From the file at instruction 3153
(`add.s64 %rd672, %rd651, 33056`):
the data run from instruction 3153 to 3156, which continues under its condition,
then the local code from 3157. -/
@[expose]
def tail_3153 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3153_cond (valueOf d)) ⟨.store 23, d.w, d.p, valueEx d.x
      (Run.r3153_facts1 (valueOf d))⟩

/-- From the file at instruction 3158
(`add.s64 %rd676, %rd651, 37120`):
the data run from instruction 3158 to 3161, which continues under its condition,
then the local code from 3162. -/
@[expose]
def tail_3158 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3158_cond (valueOf d)) ⟨.store 24, d.w, d.p, valueEx d.x
      (Run.r3158_facts1 (valueOf d))⟩

/-- From the file at instruction 3163
(`add.s64 %rd680, %rd651, 37152`):
the data run from instruction 3163 to 3166, which continues under its condition,
then the local code from 3167. -/
@[expose]
def tail_3163 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3163_cond (valueOf d)) ⟨.store 25, d.w, d.p, valueEx d.x
      (Run.r3163_facts1 (valueOf d))⟩

/-- From the file at instruction 3168
(`add.s64 %rd684, %rd651, 33280`):
the data run from instruction 3168 to 3171, which continues under its condition,
then the local code from 3172. -/
@[expose]
def tail_3168 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3168_cond (valueOf d)) ⟨.store 26, d.w, d.p, valueEx d.x
      (Run.r3168_facts1 (valueOf d))⟩

/-- From the file at instruction 3173
(`add.s64 %rd688, %rd651, 33312`):
the data run from instruction 3173 to 3176, which continues under its condition,
then the local code from 3177. -/
@[expose]
def tail_3173 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3173_cond (valueOf d)) ⟨.store 27, d.w, d.p, valueEx d.x
      (Run.r3173_facts1 (valueOf d))⟩

/-- From the file at instruction 3178
(`add.s64 %rd692, %rd651, 37376`):
the data run from instruction 3178 to 3181, which continues under its condition,
then the local code from 3182. -/
@[expose]
def tail_3178 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3178_cond (valueOf d)) ⟨.store 28, d.w, d.p, valueEx d.x
      (Run.r3178_facts1 (valueOf d))⟩

/-- From the file at instruction 3183
(`add.s64 %rd696, %rd651, 37408`):
the data run from instruction 3183 to 3186, which continues under its condition,
then the local code from 3187. -/
@[expose]
def tail_3183 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3183_cond (valueOf d)) ⟨.store 29, d.w, d.p, valueEx d.x
      (Run.r3183_facts1 (valueOf d))⟩

/-- From the file at instruction 3188
(`add.s64 %rd700, %rd651, 33536`):
the data run from instruction 3188 to 3191, which continues under its condition,
then the local code from 3192. -/
@[expose]
def tail_3188 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3188_cond (valueOf d)) ⟨.store 30, d.w, d.p, valueEx d.x
      (Run.r3188_facts1 (valueOf d))⟩

/-- From the file at instruction 3193
(`add.s64 %rd704, %rd651, 33568`):
the data run from instruction 3193 to 3196, which continues under its condition,
then the local code from 3197. -/
@[expose]
def tail_3193 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3193_cond (valueOf d)) ⟨.store 31, d.w, d.p, valueEx d.x
      (Run.r3193_facts1 (valueOf d))⟩

/-- From the file at instruction 3198
(`add.s64 %rd708, %rd651, 37632`):
the data run from instruction 3198 to 3201, which continues under its condition,
then the local code from 3202. -/
@[expose]
def tail_3198 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3198_cond (valueOf d)) ⟨.store 32, d.w, d.p, valueEx d.x
      (Run.r3198_facts1 (valueOf d))⟩

/-- From the file at instruction 3203
(`add.s64 %rd712, %rd651, 37664`):
the data run from instruction 3203 to 3206, which continues under its condition,
then the local code from 3207. -/
@[expose]
def tail_3203 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3203_cond (valueOf d)) ⟨.store 33, d.w, d.p, valueEx d.x
      (Run.r3203_facts1 (valueOf d))⟩

/-- From the file at instruction 3208
(`add.s64 %rd716, %rd651, 40960`):
the data run from instruction 3208 to 3211, which continues under its condition,
then the local code from 3212. -/
@[expose]
def tail_3208 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3208_cond (valueOf d)) ⟨.store 34, d.w, d.p, valueEx d.x
      (Run.r3208_facts1 (valueOf d))⟩

/-- From the file at instruction 3213
(`add.s64 %rd720, %rd651, 40992`):
the data run from instruction 3213 to 3216, which continues under its condition,
then the local code from 3217. -/
@[expose]
def tail_3213 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3213_cond (valueOf d)) ⟨.store 35, d.w, d.p, valueEx d.x
      (Run.r3213_facts1 (valueOf d))⟩

/-- From the file at instruction 3218
(`add.s64 %rd724, %rd651, 45056`):
the data run from instruction 3218 to 3221, which continues under its condition,
then the local code from 3222. -/
@[expose]
def tail_3218 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3218_cond (valueOf d)) ⟨.store 36, d.w, d.p, valueEx d.x
      (Run.r3218_facts1 (valueOf d))⟩

/-- From the file at instruction 3223
(`add.s64 %rd728, %rd651, 45088`):
the data run from instruction 3223 to 3226, which continues under its condition,
then the local code from 3227. -/
@[expose]
def tail_3223 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3223_cond (valueOf d)) ⟨.store 37, d.w, d.p, valueEx d.x
      (Run.r3223_facts1 (valueOf d))⟩

/-- From the file at instruction 3228
(`add.s64 %rd732, %rd651, 41216`):
the data run from instruction 3228 to 3231, which continues under its condition,
then the local code from 3232. -/
@[expose]
def tail_3228 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3228_cond (valueOf d)) ⟨.store 38, d.w, d.p, valueEx d.x
      (Run.r3228_facts1 (valueOf d))⟩

/-- From the file at instruction 3233
(`add.s64 %rd736, %rd651, 41248`):
the data run from instruction 3233 to 3236, which continues under its condition,
then the local code from 3237. -/
@[expose]
def tail_3233 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3233_cond (valueOf d)) ⟨.store 39, d.w, d.p, valueEx d.x
      (Run.r3233_facts1 (valueOf d))⟩

/-- From the file at instruction 3238
(`add.s64 %rd740, %rd651, 45312`):
the data run from instruction 3238 to 3241, which continues under its condition,
then the local code from 3242. -/
@[expose]
def tail_3238 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3238_cond (valueOf d)) ⟨.store 40, d.w, d.p, valueEx d.x
      (Run.r3238_facts1 (valueOf d))⟩

/-- From the file at instruction 3243
(`add.s64 %rd744, %rd651, 45344`):
the data run from instruction 3243 to 3246, which continues under its condition,
then the local code from 3247. -/
@[expose]
def tail_3243 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3243_cond (valueOf d)) ⟨.store 41, d.w, d.p, valueEx d.x
      (Run.r3243_facts1 (valueOf d))⟩

/-- From the file at instruction 3248
(`add.s64 %rd748, %rd651, 41472`):
the data run from instruction 3248 to 3251, which continues under its condition,
then the local code from 3252. -/
@[expose]
def tail_3248 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3248_cond (valueOf d)) ⟨.store 42, d.w, d.p, valueEx d.x
      (Run.r3248_facts1 (valueOf d))⟩

/-- From the file at instruction 3253
(`add.s64 %rd752, %rd651, 41504`):
the data run from instruction 3253 to 3256, which continues under its condition,
then the local code from 3257. -/
@[expose]
def tail_3253 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3253_cond (valueOf d)) ⟨.store 43, d.w, d.p, valueEx d.x
      (Run.r3253_facts1 (valueOf d))⟩

/-- From the file at instruction 3258
(`add.s64 %rd756, %rd651, 45568`):
the data run from instruction 3258 to 3261, which continues under its condition,
then the local code from 3262. -/
@[expose]
def tail_3258 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3258_cond (valueOf d)) ⟨.store 44, d.w, d.p, valueEx d.x
      (Run.r3258_facts1 (valueOf d))⟩

/-- From the file at instruction 3263
(`add.s64 %rd760, %rd651, 45600`):
the data run from instruction 3263 to 3266, which continues under its condition,
then the local code from 3267. -/
@[expose]
def tail_3263 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3263_cond (valueOf d)) ⟨.store 45, d.w, d.p, valueEx d.x
      (Run.r3263_facts1 (valueOf d))⟩

/-- From the file at instruction 3268
(`add.s64 %rd764, %rd651, 41728`):
the data run from instruction 3268 to 3271, which continues under its condition,
then the local code from 3272. -/
@[expose]
def tail_3268 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3268_cond (valueOf d)) ⟨.store 46, d.w, d.p, valueEx d.x
      (Run.r3268_facts1 (valueOf d))⟩

/-- From the file at instruction 3273
(`add.s64 %rd768, %rd651, 41760`):
the data run from instruction 3273 to 3276, which continues under its condition,
then the local code from 3277. -/
@[expose]
def tail_3273 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3273_cond (valueOf d)) ⟨.store 47, d.w, d.p, valueEx d.x
      (Run.r3273_facts1 (valueOf d))⟩

/-- From the file at instruction 3278
(`add.s64 %rd772, %rd651, 45824`):
the data run from instruction 3278 to 3281, which continues under its condition,
then the local code from 3282. -/
@[expose]
def tail_3278 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3278_cond (valueOf d)) ⟨.store 48, d.w, d.p, valueEx d.x
      (Run.r3278_facts1 (valueOf d))⟩

/-- From the file at instruction 3283
(`add.s64 %rd776, %rd651, 45856`):
the data run from instruction 3283 to 3286, which continues under its condition,
then the local code from 3287. -/
@[expose]
def tail_3283 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3283_cond (valueOf d)) ⟨.store 49, d.w, d.p, valueEx d.x
      (Run.r3283_facts1 (valueOf d))⟩

/-- From the file at instruction 3288
(`add.s64 %rd780, %rd651, 49152`):
the data run from instruction 3288 to 3291, which continues under its condition,
then the local code from 3292. -/
@[expose]
def tail_3288 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3288_cond (valueOf d)) ⟨.store 50, d.w, d.p, valueEx d.x
      (Run.r3288_facts1 (valueOf d))⟩

/-- From the file at instruction 3293
(`add.s64 %rd784, %rd651, 49184`):
the data run from instruction 3293 to 3296, which continues under its condition,
then the local code from 3297. -/
@[expose]
def tail_3293 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3293_cond (valueOf d)) ⟨.store 51, d.w, d.p, valueEx d.x
      (Run.r3293_facts1 (valueOf d))⟩

/-- From the file at instruction 3298
(`add.s64 %rd788, %rd651, 53248`):
the data run from instruction 3298 to 3301, which continues under its condition,
then the local code from 3302. -/
@[expose]
def tail_3298 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3298_cond (valueOf d)) ⟨.store 52, d.w, d.p, valueEx d.x
      (Run.r3298_facts1 (valueOf d))⟩

/-- From the file at instruction 3303
(`add.s64 %rd792, %rd651, 53280`):
the data run from instruction 3303 to 3306, which continues under its condition,
then the local code from 3307. -/
@[expose]
def tail_3303 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3303_cond (valueOf d)) ⟨.store 53, d.w, d.p, valueEx d.x
      (Run.r3303_facts1 (valueOf d))⟩

/-- From the file at instruction 3308
(`add.s64 %rd796, %rd651, 49408`):
the data run from instruction 3308 to 3311, which continues under its condition,
then the local code from 3312. -/
@[expose]
def tail_3308 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3308_cond (valueOf d)) ⟨.store 54, d.w, d.p, valueEx d.x
      (Run.r3308_facts1 (valueOf d))⟩

/-- From the file at instruction 3313
(`add.s64 %rd800, %rd651, 49440`):
the data run from instruction 3313 to 3316, which continues under its condition,
then the local code from 3317. -/
@[expose]
def tail_3313 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3313_cond (valueOf d)) ⟨.store 55, d.w, d.p, valueEx d.x
      (Run.r3313_facts1 (valueOf d))⟩

/-- From the file at instruction 3318
(`add.s64 %rd804, %rd651, 53504`):
the data run from instruction 3318 to 3321, which continues under its condition,
then the local code from 3322. -/
@[expose]
def tail_3318 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3318_cond (valueOf d)) ⟨.store 56, d.w, d.p, valueEx d.x
      (Run.r3318_facts1 (valueOf d))⟩

/-- From the file at instruction 3323
(`add.s64 %rd808, %rd651, 53536`):
the data run from instruction 3323 to 3326, which continues under its condition,
then the local code from 3327. -/
@[expose]
def tail_3323 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3323_cond (valueOf d)) ⟨.store 57, d.w, d.p, valueEx d.x
      (Run.r3323_facts1 (valueOf d))⟩

/-- From the file at instruction 3328
(`add.s64 %rd812, %rd651, 49664`):
the data run from instruction 3328 to 3331, which continues under its condition,
then the local code from 3332. -/
@[expose]
def tail_3328 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3328_cond (valueOf d)) ⟨.store 58, d.w, d.p, valueEx d.x
      (Run.r3328_facts1 (valueOf d))⟩

/-- From the file at instruction 3333
(`add.s64 %rd816, %rd651, 49696`):
the data run from instruction 3333 to 3336, which continues under its condition,
then the local code from 3337. -/
@[expose]
def tail_3333 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3333_cond (valueOf d)) ⟨.store 59, d.w, d.p, valueEx d.x
      (Run.r3333_facts1 (valueOf d))⟩

/-- From the file at instruction 3338
(`add.s64 %rd820, %rd651, 53760`):
the data run from instruction 3338 to 3341, which continues under its condition,
then the local code from 3342. -/
@[expose]
def tail_3338 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3338_cond (valueOf d)) ⟨.store 60, d.w, d.p, valueEx d.x
      (Run.r3338_facts1 (valueOf d))⟩

/-- From the file at instruction 3343
(`add.s64 %rd824, %rd651, 53792`):
the data run from instruction 3343 to 3346, which continues under its condition,
then the local code from 3347. -/
@[expose]
def tail_3343 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3343_cond (valueOf d)) ⟨.store 61, d.w, d.p, valueEx d.x
      (Run.r3343_facts1 (valueOf d))⟩

/-- From the file at instruction 3348
(`add.s64 %rd828, %rd651, 49920`):
the data run from instruction 3348 to 3351, which continues under its condition,
then the local code from 3352. -/
@[expose]
def tail_3348 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3348_cond (valueOf d)) ⟨.store 62, d.w, d.p, valueEx d.x
      (Run.r3348_facts1 (valueOf d))⟩

/-- From the file at instruction 3353
(`add.s64 %rd832, %rd651, 49952`):
the data run from instruction 3353 to 3356, which continues under its condition,
then the local code from 3357. -/
@[expose]
def tail_3353 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3353_cond (valueOf d)) ⟨.store 63, d.w, d.p, valueEx d.x
      (Run.r3353_facts1 (valueOf d))⟩

/-- From the file at instruction 3358
(`add.s64 %rd836, %rd651, 54016`):
the data run from instruction 3358 to 3361, which continues under its condition,
then the local code from 3362. -/
@[expose]
def tail_3358 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3358_cond (valueOf d)) ⟨.store 64, d.w, d.p, valueEx d.x
      (Run.r3358_facts1 (valueOf d))⟩

/-- From the file at instruction 3363
(`add.s64 %rd840, %rd651, 54048`):
the data run from instruction 3363 to 3366, which continues under its condition,
then the local code from 3367. -/
@[expose]
def tail_3363 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3363_cond (valueOf d)) ⟨.store 65, d.w, d.p, valueEx d.x
      (Run.r3363_facts1 (valueOf d))⟩

/-- From the file at instruction 3368
(`add.s64 %rd844, %rd651, 57344`):
the data run from instruction 3368 to 3371, which continues under its condition,
then the local code from 3372. -/
@[expose]
def tail_3368 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3368_cond (valueOf d)) ⟨.store 66, d.w, d.p, valueEx d.x
      (Run.r3368_facts1 (valueOf d))⟩

/-- From the file at instruction 3373
(`add.s64 %rd848, %rd651, 57376`):
the data run from instruction 3373 to 3376, which continues under its condition,
then the local code from 3377. -/
@[expose]
def tail_3373 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3373_cond (valueOf d)) ⟨.store 67, d.w, d.p, valueEx d.x
      (Run.r3373_facts1 (valueOf d))⟩

/-- From the file at instruction 3378
(`add.s64 %rd852, %rd651, 61440`):
the data run from instruction 3378 to 3381, which continues under its condition,
then the local code from 3382. -/
@[expose]
def tail_3378 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3378_cond (valueOf d)) ⟨.store 68, d.w, d.p, valueEx d.x
      (Run.r3378_facts1 (valueOf d))⟩

/-- From the file at instruction 3383
(`add.s64 %rd856, %rd651, 61472`):
the data run from instruction 3383 to 3386, which continues under its condition,
then the local code from 3387. -/
@[expose]
def tail_3383 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3383_cond (valueOf d)) ⟨.store 69, d.w, d.p, valueEx d.x
      (Run.r3383_facts1 (valueOf d))⟩

/-- From the file at instruction 3388
(`add.s64 %rd860, %rd651, 57600`):
the data run from instruction 3388 to 3391, which continues under its condition,
then the local code from 3392. -/
@[expose]
def tail_3388 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3388_cond (valueOf d)) ⟨.store 70, d.w, d.p, valueEx d.x
      (Run.r3388_facts1 (valueOf d))⟩

/-- From the file at instruction 3393
(`add.s64 %rd864, %rd651, 57632`):
the data run from instruction 3393 to 3396, which continues under its condition,
then the local code from 3397. -/
@[expose]
def tail_3393 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3393_cond (valueOf d)) ⟨.store 71, d.w, d.p, valueEx d.x
      (Run.r3393_facts1 (valueOf d))⟩

/-- From the file at instruction 3398
(`add.s64 %rd868, %rd651, 61696`):
the data run from instruction 3398 to 3401, which continues under its condition,
then the local code from 3402. -/
@[expose]
def tail_3398 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3398_cond (valueOf d)) ⟨.store 72, d.w, d.p, valueEx d.x
      (Run.r3398_facts1 (valueOf d))⟩

/-- From the file at instruction 3403
(`add.s64 %rd872, %rd651, 61728`):
the data run from instruction 3403 to 3406, which continues under its condition,
then the local code from 3407. -/
@[expose]
def tail_3403 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3403_cond (valueOf d)) ⟨.store 73, d.w, d.p, valueEx d.x
      (Run.r3403_facts1 (valueOf d))⟩

/-- From the file at instruction 3408
(`add.s64 %rd876, %rd651, 57856`):
the data run from instruction 3408 to 3411, which continues under its condition,
then the local code from 3412. -/
@[expose]
def tail_3408 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3408_cond (valueOf d)) ⟨.store 74, d.w, d.p, valueEx d.x
      (Run.r3408_facts1 (valueOf d))⟩

/-- From the file at instruction 3413
(`add.s64 %rd880, %rd651, 57888`):
the data run from instruction 3413 to 3416, which continues under its condition,
then the local code from 3417. -/
@[expose]
def tail_3413 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3413_cond (valueOf d)) ⟨.store 75, d.w, d.p, valueEx d.x
      (Run.r3413_facts1 (valueOf d))⟩

/-- From the file at instruction 3418
(`add.s64 %rd884, %rd651, 61952`):
the data run from instruction 3418 to 3421, which continues under its condition,
then the local code from 3422. -/
@[expose]
def tail_3418 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3418_cond (valueOf d)) ⟨.store 76, d.w, d.p, valueEx d.x
      (Run.r3418_facts1 (valueOf d))⟩

/-- From the file at instruction 3423
(`add.s64 %rd888, %rd651, 61984`):
the data run from instruction 3423 to 3426, which continues under its condition,
then the local code from 3427. -/
@[expose]
def tail_3423 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3423_cond (valueOf d)) ⟨.store 77, d.w, d.p, valueEx d.x
      (Run.r3423_facts1 (valueOf d))⟩

/-- From the file at instruction 3428
(`add.s64 %rd892, %rd651, 58112`):
the data run from instruction 3428 to 3431, which continues under its condition,
then the local code from 3432. -/
@[expose]
def tail_3428 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3428_cond (valueOf d)) ⟨.store 78, d.w, d.p, valueEx d.x
      (Run.r3428_facts1 (valueOf d))⟩

/-- From the file at instruction 3433
(`add.s64 %rd896, %rd651, 58144`):
the data run from instruction 3433 to 3436, which continues under its condition,
then the local code from 3437. -/
@[expose]
def tail_3433 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3433_cond (valueOf d)) ⟨.store 79, d.w, d.p, valueEx d.x
      (Run.r3433_facts1 (valueOf d))⟩

/-- From the file at instruction 3438
(`add.s64 %rd900, %rd651, 62208`):
the data run from instruction 3438 to 3441, which continues under its condition,
then the local code from 3442. -/
@[expose]
def tail_3438 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3438_cond (valueOf d)) ⟨.store 80, d.w, d.p, valueEx d.x
      (Run.r3438_facts1 (valueOf d))⟩

/-- From the file at instruction 3443
(`add.s64 %rd904, %rd651, 62240`):
the data run from instruction 3443 to 3446, which continues under its condition,
then the local code from 3447. -/
@[expose]
def tail_3443 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3443_cond (valueOf d)) ⟨.store 81, d.w, d.p, valueEx d.x
      (Run.r3443_facts1 (valueOf d))⟩

/-- From the file at instruction 3448
(`add.s64 %rd908, %rd651, 65536`):
the data run from instruction 3448 to 3451, which continues under its condition,
then the local code from 3452. -/
@[expose]
def tail_3448 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3448_cond (valueOf d)) ⟨.store 82, d.w, d.p, valueEx d.x
      (Run.r3448_facts1 (valueOf d))⟩

/-- From the file at instruction 3453
(`add.s64 %rd912, %rd651, 65568`):
the data run from instruction 3453 to 3456, which continues under its condition,
then the local code from 3457. -/
@[expose]
def tail_3453 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3453_cond (valueOf d)) ⟨.store 83, d.w, d.p, valueEx d.x
      (Run.r3453_facts1 (valueOf d))⟩

/-- From the file at instruction 3458
(`add.s64 %rd916, %rd651, 69632`):
the data run from instruction 3458 to 3461, which continues under its condition,
then the local code from 3462. -/
@[expose]
def tail_3458 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3458_cond (valueOf d)) ⟨.store 84, d.w, d.p, valueEx d.x
      (Run.r3458_facts1 (valueOf d))⟩

/-- From the file at instruction 3463
(`add.s64 %rd920, %rd651, 69664`):
the data run from instruction 3463 to 3466, which continues under its condition,
then the local code from 3467. -/
@[expose]
def tail_3463 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3463_cond (valueOf d)) ⟨.store 85, d.w, d.p, valueEx d.x
      (Run.r3463_facts1 (valueOf d))⟩

/-- From the file at instruction 3468
(`add.s64 %rd924, %rd651, 65792`):
the data run from instruction 3468 to 3471, which continues under its condition,
then the local code from 3472. -/
@[expose]
def tail_3468 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3468_cond (valueOf d)) ⟨.store 86, d.w, d.p, valueEx d.x
      (Run.r3468_facts1 (valueOf d))⟩

/-- From the file at instruction 3473
(`add.s64 %rd928, %rd651, 65824`):
the data run from instruction 3473 to 3476, which continues under its condition,
then the local code from 3477. -/
@[expose]
def tail_3473 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3473_cond (valueOf d)) ⟨.store 87, d.w, d.p, valueEx d.x
      (Run.r3473_facts1 (valueOf d))⟩

/-- From the file at instruction 3478
(`add.s64 %rd932, %rd651, 69888`):
the data run from instruction 3478 to 3481, which continues under its condition,
then the local code from 3482. -/
@[expose]
def tail_3478 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3478_cond (valueOf d)) ⟨.store 88, d.w, d.p, valueEx d.x
      (Run.r3478_facts1 (valueOf d))⟩

/-- From the file at instruction 3483
(`add.s64 %rd936, %rd651, 69920`):
the data run from instruction 3483 to 3486, which continues under its condition,
then the local code from 3487. -/
@[expose]
def tail_3483 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3483_cond (valueOf d)) ⟨.store 89, d.w, d.p, valueEx d.x
      (Run.r3483_facts1 (valueOf d))⟩

/-- From the file at instruction 3488
(`add.s64 %rd940, %rd651, 66048`):
the data run from instruction 3488 to 3491, which continues under its condition,
then the local code from 3492. -/
@[expose]
def tail_3488 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3488_cond (valueOf d)) ⟨.store 90, d.w, d.p, valueEx d.x
      (Run.r3488_facts1 (valueOf d))⟩

/-- From the file at instruction 3493
(`add.s64 %rd944, %rd651, 66080`):
the data run from instruction 3493 to 3496, which continues under its condition,
then the local code from 3497. -/
@[expose]
def tail_3493 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3493_cond (valueOf d)) ⟨.store 91, d.w, d.p, valueEx d.x
      (Run.r3493_facts1 (valueOf d))⟩

/-- From the file at instruction 3498
(`add.s64 %rd948, %rd651, 70144`):
the data run from instruction 3498 to 3501, which continues under its condition,
then the local code from 3502. -/
@[expose]
def tail_3498 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3498_cond (valueOf d)) ⟨.store 92, d.w, d.p, valueEx d.x
      (Run.r3498_facts1 (valueOf d))⟩

/-- From the file at instruction 3503
(`add.s64 %rd952, %rd651, 70176`):
the data run from instruction 3503 to 3506, which continues under its condition,
then the local code from 3507. -/
@[expose]
def tail_3503 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3503_cond (valueOf d)) ⟨.store 93, d.w, d.p, valueEx d.x
      (Run.r3503_facts1 (valueOf d))⟩

/-- From the file at instruction 3508
(`add.s64 %rd956, %rd651, 66304`):
the data run from instruction 3508 to 3511, which continues under its condition,
then the local code from 3512. -/
@[expose]
def tail_3508 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3508_cond (valueOf d)) ⟨.store 94, d.w, d.p, valueEx d.x
      (Run.r3508_facts1 (valueOf d))⟩

/-- From the file at instruction 3513
(`add.s64 %rd960, %rd651, 66336`):
the data run from instruction 3513 to 3516, which continues under its condition,
then the local code from 3517. -/
@[expose]
def tail_3513 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3513_cond (valueOf d)) ⟨.store 95, d.w, d.p, valueEx d.x
      (Run.r3513_facts1 (valueOf d))⟩

/-- From the file at instruction 3518
(`add.s64 %rd964, %rd651, 70400`):
the data run from instruction 3518 to 3521, which continues under its condition,
then the local code from 3522. -/
@[expose]
def tail_3518 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3518_cond (valueOf d)) ⟨.store 96, d.w, d.p, valueEx d.x
      (Run.r3518_facts1 (valueOf d))⟩

/-- From the file at instruction 3523
(`add.s64 %rd968, %rd651, 70432`):
the data run from instruction 3523 to 3526, which continues under its condition,
then the local code from 3527. -/
@[expose]
def tail_3523 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3523_cond (valueOf d)) ⟨.store 97, d.w, d.p, valueEx d.x
      (Run.r3523_facts1 (valueOf d))⟩

/-- From the file at instruction 3528
(`add.s64 %rd972, %rd651, 73728`):
the data run from instruction 3528 to 3531, which continues under its condition,
then the local code from 3532. -/
@[expose]
def tail_3528 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3528_cond (valueOf d)) ⟨.store 98, d.w, d.p, valueEx d.x
      (Run.r3528_facts1 (valueOf d))⟩

/-- From the file at instruction 3533
(`add.s64 %rd976, %rd651, 73760`):
the data run from instruction 3533 to 3536, which continues under its condition,
then the local code from 3537. -/
@[expose]
def tail_3533 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3533_cond (valueOf d)) ⟨.store 99, d.w, d.p, valueEx d.x
      (Run.r3533_facts1 (valueOf d))⟩

/-- From the file at instruction 3538
(`add.s64 %rd980, %rd651, 77824`):
the data run from instruction 3538 to 3541, which continues under its condition,
then the local code from 3542. -/
@[expose]
def tail_3538 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3538_cond (valueOf d)) ⟨.store 100, d.w, d.p, valueEx d.x
      (Run.r3538_facts1 (valueOf d))⟩

/-- From the file at instruction 3543
(`add.s64 %rd984, %rd651, 77856`):
the data run from instruction 3543 to 3546, which continues under its condition,
then the local code from 3547. -/
@[expose]
def tail_3543 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3543_cond (valueOf d)) ⟨.store 101, d.w, d.p, valueEx d.x
      (Run.r3543_facts1 (valueOf d))⟩

/-- From the file at instruction 3548
(`add.s64 %rd988, %rd651, 73984`):
the data run from instruction 3548 to 3551, which continues under its condition,
then the local code from 3552. -/
@[expose]
def tail_3548 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3548_cond (valueOf d)) ⟨.store 102, d.w, d.p, valueEx d.x
      (Run.r3548_facts1 (valueOf d))⟩

/-- From the file at instruction 3553
(`add.s64 %rd992, %rd651, 74016`):
the data run from instruction 3553 to 3556, which continues under its condition,
then the local code from 3557. -/
@[expose]
def tail_3553 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3553_cond (valueOf d)) ⟨.store 103, d.w, d.p, valueEx d.x
      (Run.r3553_facts1 (valueOf d))⟩

/-- From the file at instruction 3558
(`add.s64 %rd996, %rd651, 78080`):
the data run from instruction 3558 to 3561, which continues under its condition,
then the local code from 3562. -/
@[expose]
def tail_3558 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3558_cond (valueOf d)) ⟨.store 104, d.w, d.p, valueEx d.x
      (Run.r3558_facts1 (valueOf d))⟩

/-- From the file at instruction 3563
(`add.s64 %rd1000, %rd651, 78112`):
the data run from instruction 3563 to 3566, which continues under its condition,
then the local code from 3567. -/
@[expose]
def tail_3563 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3563_cond (valueOf d)) ⟨.store 105, d.w, d.p, valueEx d.x
      (Run.r3563_facts1 (valueOf d))⟩

/-- From the file at instruction 3568
(`add.s64 %rd1004, %rd651, 74240`):
the data run from instruction 3568 to 3571, which continues under its condition,
then the local code from 3572. -/
@[expose]
def tail_3568 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3568_cond (valueOf d)) ⟨.store 106, d.w, d.p, valueEx d.x
      (Run.r3568_facts1 (valueOf d))⟩

/-- From the file at instruction 3573
(`add.s64 %rd1008, %rd651, 74272`):
the data run from instruction 3573 to 3576, which continues under its condition,
then the local code from 3577. -/
@[expose]
def tail_3573 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3573_cond (valueOf d)) ⟨.store 107, d.w, d.p, valueEx d.x
      (Run.r3573_facts1 (valueOf d))⟩

/-- From the file at instruction 3578
(`add.s64 %rd1012, %rd651, 78336`):
the data run from instruction 3578 to 3581, which continues under its condition,
then the local code from 3582. -/
@[expose]
def tail_3578 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3578_cond (valueOf d)) ⟨.store 108, d.w, d.p, valueEx d.x
      (Run.r3578_facts1 (valueOf d))⟩

/-- From the file at instruction 3583
(`add.s64 %rd1016, %rd651, 78368`):
the data run from instruction 3583 to 3586, which continues under its condition,
then the local code from 3587. -/
@[expose]
def tail_3583 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3583_cond (valueOf d)) ⟨.store 109, d.w, d.p, valueEx d.x
      (Run.r3583_facts1 (valueOf d))⟩

/-- From the file at instruction 3588
(`add.s64 %rd1020, %rd651, 74496`):
the data run from instruction 3588 to 3591, which continues under its condition,
then the local code from 3592. -/
@[expose]
def tail_3588 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3588_cond (valueOf d)) ⟨.store 110, d.w, d.p, valueEx d.x
      (Run.r3588_facts1 (valueOf d))⟩

/-- From the file at instruction 3593
(`add.s64 %rd1024, %rd651, 74528`):
the data run from instruction 3593 to 3596, which continues under its condition,
then the local code from 3597. -/
@[expose]
def tail_3593 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3593_cond (valueOf d)) ⟨.store 111, d.w, d.p, valueEx d.x
      (Run.r3593_facts1 (valueOf d))⟩

/-- From the file at instruction 3598
(`add.s64 %rd1028, %rd651, 78592`):
the data run from instruction 3598 to 3601, which continues under its condition,
then the local code from 3602. -/
@[expose]
def tail_3598 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3598_cond (valueOf d)) ⟨.store 112, d.w, d.p, valueEx d.x
      (Run.r3598_facts1 (valueOf d))⟩

/-- From the file at instruction 3603
(`add.s64 %rd1032, %rd651, 78624`):
the data run from instruction 3603 to 3606, which continues under its condition,
then the local code from 3607. -/
@[expose]
def tail_3603 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3603_cond (valueOf d)) ⟨.store 113, d.w, d.p, valueEx d.x
      (Run.r3603_facts1 (valueOf d))⟩

/-- From the file at instruction 3608
(`add.s64 %rd1036, %rd651, 81920`):
the data run from instruction 3608 to 3611, which continues under its condition,
then the local code from 3612. -/
@[expose]
def tail_3608 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3608_cond (valueOf d)) ⟨.store 114, d.w, d.p, valueEx d.x
      (Run.r3608_facts1 (valueOf d))⟩

/-- From the file at instruction 3613
(`add.s64 %rd1040, %rd651, 81952`):
the data run from instruction 3613 to 3616, which continues under its condition,
then the local code from 3617. -/
@[expose]
def tail_3613 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3613_cond (valueOf d)) ⟨.store 115, d.w, d.p, valueEx d.x
      (Run.r3613_facts1 (valueOf d))⟩

/-- From the file at instruction 3618
(`add.s64 %rd1044, %rd651, 86016`):
the data run from instruction 3618 to 3621, which continues under its condition,
then the local code from 3622. -/
@[expose]
def tail_3618 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3618_cond (valueOf d)) ⟨.store 116, d.w, d.p, valueEx d.x
      (Run.r3618_facts1 (valueOf d))⟩

/-- From the file at instruction 3623
(`add.s64 %rd1048, %rd651, 86048`):
the data run from instruction 3623 to 3626, which continues under its condition,
then the local code from 3627. -/
@[expose]
def tail_3623 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3623_cond (valueOf d)) ⟨.store 117, d.w, d.p, valueEx d.x
      (Run.r3623_facts1 (valueOf d))⟩

/-- From the file at instruction 3628
(`add.s64 %rd1052, %rd651, 82176`):
the data run from instruction 3628 to 3631, which continues under its condition,
then the local code from 3632. -/
@[expose]
def tail_3628 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3628_cond (valueOf d)) ⟨.store 118, d.w, d.p, valueEx d.x
      (Run.r3628_facts1 (valueOf d))⟩

/-- From the file at instruction 3633
(`add.s64 %rd1056, %rd651, 82208`):
the data run from instruction 3633 to 3636, which continues under its condition,
then the local code from 3637. -/
@[expose]
def tail_3633 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3633_cond (valueOf d)) ⟨.store 119, d.w, d.p, valueEx d.x
      (Run.r3633_facts1 (valueOf d))⟩

/-- From the file at instruction 3638
(`add.s64 %rd1060, %rd651, 86272`):
the data run from instruction 3638 to 3641, which continues under its condition,
then the local code from 3642. -/
@[expose]
def tail_3638 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3638_cond (valueOf d)) ⟨.store 120, d.w, d.p, valueEx d.x
      (Run.r3638_facts1 (valueOf d))⟩

/-- From the file at instruction 3643
(`add.s64 %rd1064, %rd651, 86304`):
the data run from instruction 3643 to 3646, which continues under its condition,
then the local code from 3647. -/
@[expose]
def tail_3643 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3643_cond (valueOf d)) ⟨.store 121, d.w, d.p, valueEx d.x
      (Run.r3643_facts1 (valueOf d))⟩

/-- From the file at instruction 3648
(`add.s64 %rd1068, %rd651, 82432`):
the data run from instruction 3648 to 3651, which continues under its condition,
then the local code from 3652. -/
@[expose]
def tail_3648 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3648_cond (valueOf d)) ⟨.store 122, d.w, d.p, valueEx d.x
      (Run.r3648_facts1 (valueOf d))⟩

/-- From the file at instruction 3653
(`add.s64 %rd1072, %rd651, 82464`):
the data run from instruction 3653 to 3656, which continues under its condition,
then the local code from 3657. -/
@[expose]
def tail_3653 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3653_cond (valueOf d)) ⟨.store 123, d.w, d.p, valueEx d.x
      (Run.r3653_facts1 (valueOf d))⟩

/-- From the file at instruction 3658
(`add.s64 %rd1076, %rd651, 86528`):
the data run from instruction 3658 to 3661, which continues under its condition,
then the local code from 3662. -/
@[expose]
def tail_3658 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3658_cond (valueOf d)) ⟨.store 124, d.w, d.p, valueEx d.x
      (Run.r3658_facts1 (valueOf d))⟩

/-- From the file at instruction 3663
(`add.s64 %rd1080, %rd651, 86560`):
the data run from instruction 3663 to 3666, which continues under its condition,
then the local code from 3667. -/
@[expose]
def tail_3663 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3663_cond (valueOf d)) ⟨.store 125, d.w, d.p, valueEx d.x
      (Run.r3663_facts1 (valueOf d))⟩

/-- From the file at instruction 3668
(`add.s64 %rd1084, %rd651, 82688`):
the data run from instruction 3668 to 3671, which continues under its condition,
then the local code from 3672. -/
@[expose]
def tail_3668 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3668_cond (valueOf d)) ⟨.store 126, d.w, d.p, valueEx d.x
      (Run.r3668_facts1 (valueOf d))⟩

/-- From the file at instruction 3673
(`add.s64 %rd1088, %rd651, 82720`):
the data run from instruction 3673 to 3676, which continues under its condition,
then the local code from 3677. -/
@[expose]
def tail_3673 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3673_cond (valueOf d)) ⟨.store 127, d.w, d.p, valueEx d.x
      (Run.r3673_facts1 (valueOf d))⟩

/-- From the file at instruction 3678
(`add.s64 %rd1092, %rd651, 86784`):
the data run from instruction 3678 to 3681, which continues under its condition,
then the local code from 3682. -/
@[expose]
def tail_3678 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3678_cond (valueOf d)) ⟨.store 128, d.w, d.p, valueEx d.x
      (Run.r3678_facts1 (valueOf d))⟩

/-- From the file at instruction 3683
(`add.s64 %rd1096, %rd651, 86816`):
the data run from instruction 3683 to 3686, which continues under its condition,
then the local code from 3687. -/
@[expose]
def tail_3683 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3683_cond (valueOf d)) ⟨.store 129, d.w, d.p, valueEx d.x
      (Run.r3683_facts1 (valueOf d))⟩

/-- From the file at instruction 3688
(`add.s64 %rd1100, %rd651, 90112`):
the data run from instruction 3688 to 3691, which continues under its condition,
then the local code from 3692. -/
@[expose]
def tail_3688 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3688_cond (valueOf d)) ⟨.store 130, d.w, d.p, valueEx d.x
      (Run.r3688_facts1 (valueOf d))⟩

/-- From the file at instruction 3693
(`add.s64 %rd1104, %rd651, 90144`):
the data run from instruction 3693 to 3696, which continues under its condition,
then the local code from 3697. -/
@[expose]
def tail_3693 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3693_cond (valueOf d)) ⟨.store 131, d.w, d.p, valueEx d.x
      (Run.r3693_facts1 (valueOf d))⟩

/-- From the file at instruction 3698
(`add.s64 %rd1108, %rd651, 94208`):
the data run from instruction 3698 to 3701, which continues under its condition,
then the local code from 3702. -/
@[expose]
def tail_3698 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3698_cond (valueOf d)) ⟨.store 132, d.w, d.p, valueEx d.x
      (Run.r3698_facts1 (valueOf d))⟩

/-- From the file at instruction 3703
(`add.s64 %rd1112, %rd651, 94240`):
the data run from instruction 3703 to 3706, which continues under its condition,
then the local code from 3707. -/
@[expose]
def tail_3703 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3703_cond (valueOf d)) ⟨.store 133, d.w, d.p, valueEx d.x
      (Run.r3703_facts1 (valueOf d))⟩

/-- From the file at instruction 3708
(`add.s64 %rd1116, %rd651, 90368`):
the data run from instruction 3708 to 3711, which continues under its condition,
then the local code from 3712. -/
@[expose]
def tail_3708 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3708_cond (valueOf d)) ⟨.store 134, d.w, d.p, valueEx d.x
      (Run.r3708_facts1 (valueOf d))⟩

/-- From the file at instruction 3713
(`add.s64 %rd1120, %rd651, 90400`):
the data run from instruction 3713 to 3716, which continues under its condition,
then the local code from 3717. -/
@[expose]
def tail_3713 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3713_cond (valueOf d)) ⟨.store 135, d.w, d.p, valueEx d.x
      (Run.r3713_facts1 (valueOf d))⟩

/-- From the file at instruction 3718
(`add.s64 %rd1124, %rd651, 94464`):
the data run from instruction 3718 to 3721, which continues under its condition,
then the local code from 3722. -/
@[expose]
def tail_3718 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3718_cond (valueOf d)) ⟨.store 136, d.w, d.p, valueEx d.x
      (Run.r3718_facts1 (valueOf d))⟩

/-- From the file at instruction 3723
(`add.s64 %rd1128, %rd651, 94496`):
the data run from instruction 3723 to 3726, which continues under its condition,
then the local code from 3727. -/
@[expose]
def tail_3723 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3723_cond (valueOf d)) ⟨.store 137, d.w, d.p, valueEx d.x
      (Run.r3723_facts1 (valueOf d))⟩

/-- From the file at instruction 3728
(`add.s64 %rd1132, %rd651, 90624`):
the data run from instruction 3728 to 3731, which continues under its condition,
then the local code from 3732. -/
@[expose]
def tail_3728 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3728_cond (valueOf d)) ⟨.store 138, d.w, d.p, valueEx d.x
      (Run.r3728_facts1 (valueOf d))⟩

/-- From the file at instruction 3733
(`add.s64 %rd1136, %rd651, 90656`):
the data run from instruction 3733 to 3736, which continues under its condition,
then the local code from 3737. -/
@[expose]
def tail_3733 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3733_cond (valueOf d)) ⟨.store 139, d.w, d.p, valueEx d.x
      (Run.r3733_facts1 (valueOf d))⟩

/-- From the file at instruction 3738
(`add.s64 %rd1140, %rd651, 94720`):
the data run from instruction 3738 to 3741, which continues under its condition,
then the local code from 3742. -/
@[expose]
def tail_3738 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3738_cond (valueOf d)) ⟨.store 140, d.w, d.p, valueEx d.x
      (Run.r3738_facts1 (valueOf d))⟩

/-- From the file at instruction 3743
(`add.s64 %rd1144, %rd651, 94752`):
the data run from instruction 3743 to 3746, which continues under its condition,
then the local code from 3747. -/
@[expose]
def tail_3743 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3743_cond (valueOf d)) ⟨.store 141, d.w, d.p, valueEx d.x
      (Run.r3743_facts1 (valueOf d))⟩

/-- From the file at instruction 3748
(`add.s64 %rd1148, %rd651, 90880`):
the data run from instruction 3748 to 3751, which continues under its condition,
then the local code from 3752. -/
@[expose]
def tail_3748 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3748_cond (valueOf d)) ⟨.store 142, d.w, d.p, valueEx d.x
      (Run.r3748_facts1 (valueOf d))⟩

/-- From the file at instruction 3753
(`add.s64 %rd1152, %rd651, 90912`):
the data run from instruction 3753 to 3756, which continues under its condition,
then the local code from 3757. -/
@[expose]
def tail_3753 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3753_cond (valueOf d)) ⟨.store 143, d.w, d.p, valueEx d.x
      (Run.r3753_facts1 (valueOf d))⟩

/-- From the file at instruction 3758
(`add.s64 %rd1156, %rd651, 94976`):
the data run from instruction 3758 to 3761, which continues under its condition,
then the local code from 3762. -/
@[expose]
def tail_3758 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3758_cond (valueOf d)) ⟨.store 144, d.w, d.p, valueEx d.x
      (Run.r3758_facts1 (valueOf d))⟩

/-- From the file at instruction 3763
(`add.s64 %rd1160, %rd651, 95008`):
the data run from instruction 3763 to 3766, which continues under its condition,
then the local code from 3767. -/
@[expose]
def tail_3763 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  across (Run.r3763_cond (valueOf d)) ⟨.store 145, d.w, d.p, valueEx d.x
      (Run.r3763_facts1 (valueOf d))⟩

/-- The local code from instruction 3778, which evaluation does not run
(`ld.param.b32 %r1789, [PARAM13]`),
to the next cut points, from the file there (the site of `d` is carried along and
not read). -/
@[expose]
def tail_3778 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3778: ld.param.b32 %r1789, [PARAM13]
  let r2095 : BitVec 64 := (r32 (paramBits L 13))
  -- 3779: mov.u32 %r1781, %ctaid.x
  let r2087 : BitVec 64 := (sreg ((L.ctaidOf (g / L.block)).get .x))
  -- 3780: mov.u32 %r1782, %ctaid.y
  let r2088 : BitVec 64 := (sreg ((L.ctaidOf (g / L.block)).get .y))
  -- 3781: mad.lo.s32 %r1750, %r1789, %r1781, %r1782
  let r2056 : BitVec 64 := (mad32 r2095 r2087 r2088)
  -- 3783: mov.b32 %r1783, shared_mem
  let r2089 : BitVec 64 := (sreg L.sharedBase)
  -- 3784: add.s32 %r1748, %r1783, 32768
  let r2054 : BitVec 64 := (addi r2089 32768)
  -- 3785: mov.b32 %r1749, 0
  let r2055 : BitVec 64 := (i32 0)
  ⟨.tensorCopy 242, setW [(2056, r2056), (2089, r2089), (2054, r2054), (2055, r2055)] d.w, d.p, d.x⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

end

section

/-! # Carry register transitions -/

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

/-- After `load_64` (930: `ld.b32 %r1874, [%rd248]`). -/
@[expose]
def after_load_64 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 65, d.w, d.p, valueEx (valueEx d.x [(2180, v)])
      (Run.r931_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2180, v)]⟩))⟩

/-- After `load_65` (935: `ld.b32 %r1873, [%rd252]`). -/
@[expose]
def after_load_65 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 66, d.w, d.p, valueEx (valueEx d.x [(2179, v)])
      (Run.r936_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2179, v)]⟩))⟩

/-- After `load_66` (940: `ld.b32 %r1872, [%rd256]`). -/
@[expose]
def after_load_66 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 67, d.w, d.p, valueEx (valueEx d.x [(2178, v)])
      (Run.r941_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2178, v)]⟩))⟩

/-- After `load_67` (945: `ld.b32 %r1871, [%rd260]`). -/
@[expose]
def after_load_67 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 68, d.w, d.p, valueEx (valueEx d.x [(2177, v)])
      (Run.r946_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2177, v)]⟩))⟩

/-- After `load_68` (950: `ld.b32 %r1870, [%rd264]`). -/
@[expose]
def after_load_68 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 69, d.w, d.p, valueEx (valueEx d.x [(2176, v)])
      (Run.r951_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2176, v)]⟩))⟩

/-- After `load_69` (955: `ld.b32 %r1869, [%rd268]`). -/
@[expose]
def after_load_69 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 70, d.w, d.p, valueEx (valueEx d.x [(2175, v)])
      (Run.r956_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2175, v)]⟩))⟩

/-- After `load_70` (960: `ld.b32 %r1868, [%rd272]`). -/
@[expose]
def after_load_70 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 71, d.w, d.p, valueEx (valueEx d.x [(2174, v)])
      (Run.r961_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2174, v)]⟩))⟩

/-- After `load_71` (965: `ld.b32 %r1867, [%rd276]`). -/
@[expose]
def after_load_71 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 72, d.w, d.p, valueEx (valueEx d.x [(2173, v)])
      (Run.r966_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2173, v)]⟩))⟩

/-- After `load_72` (970: `ld.b32 %r1866, [%rd280]`). -/
@[expose]
def after_load_72 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 73, d.w, d.p, valueEx (valueEx d.x [(2172, v)])
      (Run.r971_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2172, v)]⟩))⟩

/-- After `load_73` (975: `ld.b32 %r1865, [%rd284]`). -/
@[expose]
def after_load_73 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 74, d.w, d.p, valueEx (valueEx d.x [(2171, v)])
      (Run.r976_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2171, v)]⟩))⟩

/-- After `load_74` (980: `ld.b32 %r1864, [%rd288]`). -/
@[expose]
def after_load_74 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 75, d.w, d.p, valueEx (valueEx d.x [(2170, v)])
      (Run.r981_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2170, v)]⟩))⟩

/-- After `load_75` (985: `ld.b32 %r1863, [%rd292]`). -/
@[expose]
def after_load_75 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 76, d.w, d.p, valueEx (valueEx d.x [(2169, v)])
      (Run.r986_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2169, v)]⟩))⟩

/-- After `load_76` (990: `ld.b32 %r1862, [%rd296]`). -/
@[expose]
def after_load_76 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 77, d.w, d.p, valueEx (valueEx d.x [(2168, v)])
      (Run.r991_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2168, v)]⟩))⟩

/-- After `load_77` (995: `ld.b32 %r1861, [%rd300]`). -/
@[expose]
def after_load_77 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 78, d.w, d.p, valueEx (valueEx d.x [(2167, v)])
      (Run.r996_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2167, v)]⟩))⟩

/-- After `load_78` (1000: `ld.b32 %r1860, [%rd304]`). -/
@[expose]
def after_load_78 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 79, d.w, d.p, valueEx (valueEx d.x [(2166, v)])
      (Run.r1001_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2166, v)]⟩))⟩

/-- After `load_79` (1005: `ld.b32 %r1859, [%rd308]`). -/
@[expose]
def after_load_79 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 80, d.w, d.p, valueEx (valueEx d.x [(2165, v)])
      (Run.r1006_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2165, v)]⟩))⟩

/-- After `load_80` (1010: `ld.b32 %r1858, [%rd312]`). -/
@[expose]
def after_load_80 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 81, d.w, d.p, valueEx (valueEx d.x [(2164, v)])
      (Run.r1011_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2164, v)]⟩))⟩

/-- After `load_81` (1015: `ld.b32 %r1857, [%rd316]`). -/
@[expose]
def after_load_81 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 82, d.w, d.p, valueEx (valueEx d.x [(2163, v)])
      (Run.r1016_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2163, v)]⟩))⟩

/-- After `load_82` (1020: `ld.b32 %r1856, [%rd320]`). -/
@[expose]
def after_load_82 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 83, d.w, d.p, valueEx (valueEx d.x [(2162, v)])
      (Run.r1021_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2162, v)]⟩))⟩

/-- After `load_83` (1025: `ld.b32 %r1855, [%rd324]`). -/
@[expose]
def after_load_83 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 84, d.w, d.p, valueEx (valueEx d.x [(2161, v)])
      (Run.r1026_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2161, v)]⟩))⟩

/-- After `load_84` (1030: `ld.b32 %r1854, [%rd328]`). -/
@[expose]
def after_load_84 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 85, d.w, d.p, valueEx (valueEx d.x [(2160, v)])
      (Run.r1031_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2160, v)]⟩))⟩

/-- After `load_85` (1035: `ld.b32 %r1853, [%rd332]`). -/
@[expose]
def after_load_85 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 86, d.w, d.p, valueEx (valueEx d.x [(2159, v)])
      (Run.r1036_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2159, v)]⟩))⟩

/-- After `load_86` (1040: `ld.b32 %r1852, [%rd336]`). -/
@[expose]
def after_load_86 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 87, d.w, d.p, valueEx (valueEx d.x [(2158, v)])
      (Run.r1041_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2158, v)]⟩))⟩

/-- After `load_87` (1045: `ld.b32 %r1851, [%rd340]`). -/
@[expose]
def after_load_87 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 88, d.w, d.p, valueEx (valueEx d.x [(2157, v)])
      (Run.r1046_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2157, v)]⟩))⟩

/-- After `load_88` (1050: `ld.b32 %r1850, [%rd344]`). -/
@[expose]
def after_load_88 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 89, d.w, d.p, valueEx (valueEx d.x [(2156, v)])
      (Run.r1051_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2156, v)]⟩))⟩

/-- After `load_89` (1055: `ld.b32 %r1849, [%rd348]`). -/
@[expose]
def after_load_89 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 90, d.w, d.p, valueEx (valueEx d.x [(2155, v)])
      (Run.r1056_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2155, v)]⟩))⟩

/-- After `load_90` (1060: `ld.b32 %r1848, [%rd352]`). -/
@[expose]
def after_load_90 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 91, d.w, d.p, valueEx (valueEx d.x [(2154, v)])
      (Run.r1061_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2154, v)]⟩))⟩

/-- After `load_91` (1065: `ld.b32 %r1847, [%rd356]`). -/
@[expose]
def after_load_91 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 92, d.w, d.p, valueEx (valueEx d.x [(2153, v)])
      (Run.r1066_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2153, v)]⟩))⟩

/-- After `load_92` (1070: `ld.b32 %r1846, [%rd360]`). -/
@[expose]
def after_load_92 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 93, d.w, d.p, valueEx (valueEx d.x [(2152, v)])
      (Run.r1071_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2152, v)]⟩))⟩

/-- After `load_93` (1075: `ld.b32 %r1845, [%rd364]`). -/
@[expose]
def after_load_93 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 94, d.w, d.p, valueEx (valueEx d.x [(2151, v)])
      (Run.r1076_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2151, v)]⟩))⟩

/-- After `load_94` (1080: `ld.b32 %r1844, [%rd368]`). -/
@[expose]
def after_load_94 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 95, d.w, d.p, valueEx (valueEx d.x [(2150, v)])
      (Run.r1081_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2150, v)]⟩))⟩

/-- After `load_95` (1085: `ld.b32 %r1843, [%rd372]`). -/
@[expose]
def after_load_95 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 96, d.w, d.p, valueEx (valueEx d.x [(2149, v)])
      (Run.r1086_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2149, v)]⟩))⟩

/-- After `load_96` (1090: `ld.b32 %r1842, [%rd376]`). -/
@[expose]
def after_load_96 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 97, d.w, d.p, valueEx (valueEx d.x [(2148, v)])
      (Run.r1091_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2148, v)]⟩))⟩

/-- After `load_97` (1095: `ld.b32 %r1841, [%rd380]`). -/
@[expose]
def after_load_97 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 98, d.w, d.p, valueEx (valueEx d.x [(2147, v)])
      (Run.r1096_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2147, v)]⟩))⟩

/-- After `load_98` (1100: `ld.b32 %r1840, [%rd384]`). -/
@[expose]
def after_load_98 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 99, d.w, d.p, valueEx (valueEx d.x [(2146, v)])
      (Run.r1101_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2146, v)]⟩))⟩

/-- After `load_99` (1105: `ld.b32 %r1839, [%rd388]`). -/
@[expose]
def after_load_99 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 100, d.w, d.p, valueEx (valueEx d.x [(2145, v)])
      (Run.r1106_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2145, v)]⟩))⟩

/-- After `load_100` (1110: `ld.b32 %r1838, [%rd392]`). -/
@[expose]
def after_load_100 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 101, d.w, d.p, valueEx (valueEx d.x [(2144, v)])
      (Run.r1111_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2144, v)]⟩))⟩

/-- After `load_101` (1115: `ld.b32 %r1837, [%rd396]`). -/
@[expose]
def after_load_101 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 102, d.w, d.p, valueEx (valueEx d.x [(2143, v)])
      (Run.r1116_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2143, v)]⟩))⟩

/-- After `load_102` (1120: `ld.b32 %r1836, [%rd400]`). -/
@[expose]
def after_load_102 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 103, d.w, d.p, valueEx (valueEx d.x [(2142, v)])
      (Run.r1121_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2142, v)]⟩))⟩

/-- After `load_103` (1125: `ld.b32 %r1835, [%rd404]`). -/
@[expose]
def after_load_103 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 104, d.w, d.p, valueEx (valueEx d.x [(2141, v)])
      (Run.r1126_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2141, v)]⟩))⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

/-- After `load_104` (1130: `ld.b32 %r1834, [%rd408]`). -/
@[expose]
def after_load_104 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 105, d.w, d.p, valueEx (valueEx d.x [(2140, v)])
      (Run.r1131_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2140, v)]⟩))⟩

/-- After `load_105` (1135: `ld.b32 %r1833, [%rd412]`). -/
@[expose]
def after_load_105 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 106, d.w, d.p, valueEx (valueEx d.x [(2139, v)])
      (Run.r1136_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2139, v)]⟩))⟩

/-- After `load_106` (1140: `ld.b32 %r1832, [%rd416]`). -/
@[expose]
def after_load_106 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 107, d.w, d.p, valueEx (valueEx d.x [(2138, v)])
      (Run.r1141_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2138, v)]⟩))⟩

/-- After `load_107` (1145: `ld.b32 %r1831, [%rd420]`). -/
@[expose]
def after_load_107 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 108, d.w, d.p, valueEx (valueEx d.x [(2137, v)])
      (Run.r1146_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2137, v)]⟩))⟩

/-- After `load_108` (1150: `ld.b32 %r1830, [%rd424]`). -/
@[expose]
def after_load_108 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 109, d.w, d.p, valueEx (valueEx d.x [(2136, v)])
      (Run.r1151_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2136, v)]⟩))⟩

/-- After `load_109` (1155: `ld.b32 %r1829, [%rd428]`). -/
@[expose]
def after_load_109 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 110, d.w, d.p, valueEx (valueEx d.x [(2135, v)])
      (Run.r1156_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2135, v)]⟩))⟩

/-- After `load_110` (1160: `ld.b32 %r1828, [%rd432]`). -/
@[expose]
def after_load_110 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 111, d.w, d.p, valueEx (valueEx d.x [(2134, v)])
      (Run.r1161_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2134, v)]⟩))⟩

/-- After `load_111` (1165: `ld.b32 %r1827, [%rd436]`). -/
@[expose]
def after_load_111 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 112, d.w, d.p, valueEx (valueEx d.x [(2133, v)])
      (Run.r1166_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2133, v)]⟩))⟩

/-- After `load_112` (1170: `ld.b32 %r1826, [%rd440]`). -/
@[expose]
def after_load_112 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 113, d.w, d.p, valueEx (valueEx d.x [(2132, v)])
      (Run.r1171_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2132, v)]⟩))⟩

/-- After `load_113` (1175: `ld.b32 %r1825, [%rd444]`). -/
@[expose]
def after_load_113 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 114, d.w, d.p, valueEx (valueEx d.x [(2131, v)])
      (Run.r1176_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2131, v)]⟩))⟩

/-- After `load_114` (1180: `ld.b32 %r1824, [%rd448]`). -/
@[expose]
def after_load_114 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 115, d.w, d.p, valueEx (valueEx d.x [(2130, v)])
      (Run.r1181_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2130, v)]⟩))⟩

/-- After `load_115` (1185: `ld.b32 %r1823, [%rd452]`). -/
@[expose]
def after_load_115 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 116, d.w, d.p, valueEx (valueEx d.x [(2129, v)])
      (Run.r1186_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2129, v)]⟩))⟩

/-- After `load_116` (1190: `ld.b32 %r1822, [%rd456]`). -/
@[expose]
def after_load_116 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 117, d.w, d.p, valueEx (valueEx d.x [(2128, v)])
      (Run.r1191_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2128, v)]⟩))⟩

/-- After `load_117` (1195: `ld.b32 %r1821, [%rd460]`). -/
@[expose]
def after_load_117 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 118, d.w, d.p, valueEx (valueEx d.x [(2127, v)])
      (Run.r1196_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2127, v)]⟩))⟩

/-- After `load_118` (1200: `ld.b32 %r1820, [%rd464]`). -/
@[expose]
def after_load_118 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 119, d.w, d.p, valueEx (valueEx d.x [(2126, v)])
      (Run.r1201_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2126, v)]⟩))⟩

/-- After `load_119` (1205: `ld.b32 %r1819, [%rd468]`). -/
@[expose]
def after_load_119 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 120, d.w, d.p, valueEx (valueEx d.x [(2125, v)])
      (Run.r1206_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2125, v)]⟩))⟩

/-- After `load_120` (1210: `ld.b32 %r1818, [%rd472]`). -/
@[expose]
def after_load_120 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 121, d.w, d.p, valueEx (valueEx d.x [(2124, v)])
      (Run.r1211_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2124, v)]⟩))⟩

/-- After `load_121` (1215: `ld.b32 %r1817, [%rd476]`). -/
@[expose]
def after_load_121 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 122, d.w, d.p, valueEx (valueEx d.x [(2123, v)])
      (Run.r1216_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2123, v)]⟩))⟩

/-- After `load_122` (1220: `ld.b32 %r1816, [%rd480]`). -/
@[expose]
def after_load_122 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 123, d.w, d.p, valueEx (valueEx d.x [(2122, v)])
      (Run.r1221_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2122, v)]⟩))⟩

/-- After `load_123` (1225: `ld.b32 %r1815, [%rd484]`). -/
@[expose]
def after_load_123 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 124, d.w, d.p, valueEx (valueEx d.x [(2121, v)])
      (Run.r1226_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2121, v)]⟩))⟩

/-- After `load_124` (1230: `ld.b32 %r1814, [%rd488]`). -/
@[expose]
def after_load_124 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 125, d.w, d.p, valueEx (valueEx d.x [(2120, v)])
      (Run.r1231_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2120, v)]⟩))⟩

/-- After `load_125` (1235: `ld.b32 %r1813, [%rd492]`). -/
@[expose]
def after_load_125 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 126, d.w, d.p, valueEx (valueEx d.x [(2119, v)])
      (Run.r1236_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2119, v)]⟩))⟩

/-- After `load_126` (1240: `ld.b32 %r1812, [%rd496]`). -/
@[expose]
def after_load_126 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 127, d.w, d.p, valueEx (valueEx d.x [(2118, v)])
      (Run.r1241_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2118, v)]⟩))⟩

/-- After `load_127` (1245: `ld.b32 %r1908, [%rd500]`). -/
@[expose]
def after_load_127 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 128, d.w, d.p, valueEx (valueEx d.x [(2214, v)])
      (Run.r1246_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2214, v)]⟩))⟩

/-- After `load_128` (1250: `ld.b32 %r1909, [%rd504]`). -/
@[expose]
def after_load_128 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 129, d.w, d.p, valueEx (valueEx d.x [(2215, v)])
      (Run.r1251_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2215, v)]⟩))⟩

/-- After `load_129` (1255: `ld.b32 %r1910, [%rd508]`). -/
@[expose]
def after_load_129 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 130, d.w, d.p, valueEx (valueEx d.x [(2216, v)])
      (Run.r1256_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2216, v)]⟩))⟩

/-- After `load_130` (1260: `ld.b32 %r1911, [%rd512]`). -/
@[expose]
def after_load_130 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 131, d.w, d.p, valueEx (valueEx d.x [(2217, v)])
      (Run.r1261_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2217, v)]⟩))⟩

/-- After `load_131` (1265: `ld.b32 %r1912, [%rd516]`). -/
@[expose]
def after_load_131 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 132, d.w, d.p, valueEx (valueEx d.x [(2218, v)])
      (Run.r1266_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2218, v)]⟩))⟩

/-- After `load_132` (1270: `ld.b32 %r1913, [%rd520]`). -/
@[expose]
def after_load_132 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 133, d.w, d.p, valueEx (valueEx d.x [(2219, v)])
      (Run.r1271_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2219, v)]⟩))⟩

/-- After `load_133` (1275: `ld.b32 %r1914, [%rd524]`). -/
@[expose]
def after_load_133 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 134, d.w, d.p, valueEx (valueEx d.x [(2220, v)])
      (Run.r1276_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2220, v)]⟩))⟩

/-- After `load_134` (1280: `ld.b32 %r1915, [%rd528]`). -/
@[expose]
def after_load_134 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 135, d.w, d.p, valueEx (valueEx d.x [(2221, v)])
      (Run.r1281_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2221, v)]⟩))⟩

/-- After `load_135` (1285: `ld.b32 %r1916, [%rd532]`). -/
@[expose]
def after_load_135 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 136, d.w, d.p, valueEx (valueEx d.x [(2222, v)])
      (Run.r1286_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2222, v)]⟩))⟩

/-- After `load_136` (1290: `ld.b32 %r1917, [%rd536]`). -/
@[expose]
def after_load_136 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 137, d.w, d.p, valueEx (valueEx d.x [(2223, v)])
      (Run.r1291_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2223, v)]⟩))⟩

/-- After `load_137` (1295: `ld.b32 %r1918, [%rd540]`). -/
@[expose]
def after_load_137 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 138, d.w, d.p, valueEx (valueEx d.x [(2224, v)])
      (Run.r1296_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2224, v)]⟩))⟩

/-- After `load_138` (1300: `ld.b32 %r1919, [%rd544]`). -/
@[expose]
def after_load_138 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 139, d.w, d.p, valueEx (valueEx d.x [(2225, v)])
      (Run.r1301_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2225, v)]⟩))⟩

/-- After `load_139` (1305: `ld.b32 %r1920, [%rd548]`). -/
@[expose]
def after_load_139 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 140, d.w, d.p, valueEx (valueEx d.x [(2226, v)])
      (Run.r1306_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2226, v)]⟩))⟩

/-- After `load_140` (1310: `ld.b32 %r1921, [%rd552]`). -/
@[expose]
def after_load_140 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 141, d.w, d.p, valueEx (valueEx d.x [(2227, v)])
      (Run.r1311_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2227, v)]⟩))⟩

/-- After `load_141` (1315: `ld.b32 %r1922, [%rd556]`). -/
@[expose]
def after_load_141 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 142, d.w, d.p, valueEx (valueEx d.x [(2228, v)])
      (Run.r1316_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2228, v)]⟩))⟩

/-- After `load_142` (1320: `ld.b32 %r1923, [%rd560]`). -/
@[expose]
def after_load_142 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 143, d.w, d.p, valueEx (valueEx d.x [(2229, v)])
      (Run.r1321_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2229, v)]⟩))⟩

/-- After `load_143` (1325: `ld.b32 %r1924, [%rd564]`). -/
@[expose]
def after_load_143 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 144, d.w, d.p, valueEx (valueEx d.x [(2230, v)])
      (Run.r1326_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2230, v)]⟩))⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

/-- After `load_144` (1330: `ld.b32 %r1925, [%rd568]`). -/
@[expose]
def after_load_144 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 145, d.w, d.p, valueEx (valueEx d.x [(2231, v)])
      (Run.r1331_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2231, v)]⟩))⟩

/-- After `load_145` (1335: `ld.b32 %r1926, [%rd572]`). -/
@[expose]
def after_load_145 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 146, d.w, d.p, valueEx (valueEx d.x [(2232, v)])
      (Run.r1336_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2232, v)]⟩))⟩

/-- After `load_146` (1340: `ld.b32 %r1927, [%rd576]`). -/
@[expose]
def after_load_146 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 147, d.w, d.p, valueEx (valueEx d.x [(2233, v)])
      (Run.r1341_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2233, v)]⟩))⟩

/-- After `load_147` (1345: `ld.b32 %r1928, [%rd580]`). -/
@[expose]
def after_load_147 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 148, d.w, d.p, valueEx (valueEx d.x [(2234, v)])
      (Run.r1346_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2234, v)]⟩))⟩

/-- After `load_148` (1350: `ld.b32 %r1929, [%rd584]`). -/
@[expose]
def after_load_148 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 149, d.w, d.p, valueEx (valueEx d.x [(2235, v)])
      (Run.r1351_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2235, v)]⟩))⟩

/-- After `load_149` (1355: `ld.b32 %r1930, [%rd588]`). -/
@[expose]
def after_load_149 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 150, d.w, d.p, valueEx (valueEx d.x [(2236, v)])
      (Run.r1356_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2236, v)]⟩))⟩

/-- After `load_150` (1360: `ld.b32 %r1931, [%rd592]`). -/
@[expose]
def after_load_150 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 151, d.w, d.p, valueEx (valueEx d.x [(2237, v)])
      (Run.r1361_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2237, v)]⟩))⟩

/-- After `load_151` (1365: `ld.b32 %r1932, [%rd596]`). -/
@[expose]
def after_load_151 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 152, d.w, d.p, valueEx (valueEx d.x [(2238, v)])
      (Run.r1366_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2238, v)]⟩))⟩

/-- After `load_152` (1370: `ld.b32 %r1933, [%rd600]`). -/
@[expose]
def after_load_152 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 153, d.w, d.p, valueEx (valueEx d.x [(2239, v)])
      (Run.r1371_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2239, v)]⟩))⟩

/-- After `load_153` (1375: `ld.b32 %r1934, [%rd604]`). -/
@[expose]
def after_load_153 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 154, d.w, d.p, valueEx (valueEx d.x [(2240, v)])
      (Run.r1376_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2240, v)]⟩))⟩

/-- After `load_154` (1380: `ld.b32 %r1935, [%rd608]`). -/
@[expose]
def after_load_154 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 155, d.w, d.p, valueEx (valueEx d.x [(2241, v)])
      (Run.r1381_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2241, v)]⟩))⟩

/-- After `load_155` (1385: `ld.b32 %r1936, [%rd612]`). -/
@[expose]
def after_load_155 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 156, d.w, d.p, valueEx (valueEx d.x [(2242, v)])
      (Run.r1386_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2242, v)]⟩))⟩

/-- After `load_156` (1390: `ld.b32 %r1937, [%rd616]`). -/
@[expose]
def after_load_156 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 157, d.w, d.p, valueEx (valueEx d.x [(2243, v)])
      (Run.r1391_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2243, v)]⟩))⟩

/-- After `load_157` (1395: `ld.b32 %r1938, [%rd620]`). -/
@[expose]
def after_load_157 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 158, d.w, d.p, valueEx (valueEx d.x [(2244, v)])
      (Run.r1396_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2244, v)]⟩))⟩

/-- After `load_158` (1400: `ld.b32 %r1939, [%rd624]`). -/
@[expose]
def after_load_158 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.fenceProxy 1, d.w, d.p, valueEx d.x [(2245, v)]⟩

/-- After `fenceProxy_1` (1401: `fence.proxy.async.shared::cta `). -/
@[expose]
def after_fenceProxy_1 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.bar 5, d.w, d.p, d.x⟩

/-- After `bar_5` (1402: `bar.sync 0`). -/
@[expose]
def after_bar_5 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1403: and.b32 %r360, %r1, 224
  let r666 : BitVec 64 := (andi (d.w 307) 224)
  -- 1404: setp.ne.b32 %p31, %r360, 128
  let p31 : Bool := (scmpi .ne .b r666 128)
  -- 1405: setp.eq.b32 %p32, %r180, 0
  let p32 : Bool := (scmpi .eq .b (d.w 486) 0)
  -- 1406: or.pred %p33, %p31, %p32
  let p33 : Bool := (p31 || p32)
  if p33 then
    -- 2106: mov.u32 %r18, %tid.x
    let r324 : BitVec 64 := (sreg ((L.tidOf g).get .x))
    -- 2107: setp.lt.u32 %p48, %r18, 128
    let p48 : Bool := (scmpi .lt .u r324 128)
    -- 2108: setp.lt.u32 %p49, %r18, 160
    let p49 : Bool := (scmpi .lt .u r324 160)
    -- 2109: selp.b32 %r761, 1, 2, %p49
    let r1067 : BitVec 64 := (sel p49 (i32 1) (i32 2))
    -- 2110: selp.b32 %r760, 0, %r761, %p48
    let r1066 : BitVec 64 := (sel p48 (i32 0) r1067)
    -- 2111: setp.eq.b32 %p50, %r760, 2
    let p50 : Bool := (scmpi .eq .b r1066 2)
    if p50 then
      -- 2945: setp.eq.b32 %p52, %r180, 0
      let p52 : Bool := (scmpi .eq .b (d.w 486) 0)
      -- 2946: setp.lt.s32 %p53, %r8, 1
      let p53 : Bool := (scmpi .lt .s (d.w 314) 1)
      -- 2947: or.pred %p54, %p52, %p53
      let p54 : Bool := (p52 || p53)
      if p54 then
        -- 3111: mov.u32 %r1736, %tid.x
        let r2042 : BitVec 64 := (sreg ((L.tidOf g).get .x))
        -- 3112: setp.gt.u32 %p77, %r1736, 127
        let p77 : Bool := (scmpi .gt .u r2042 127)
        ⟨.bar 7, setW [(2042, r2042)] d.w, setP [(77, p77)] d.p, d.x⟩
      else
        tail_2949 L g ⟨d.site, d.w, d.p, d.x⟩
    else
      -- 2113: setp.ne.b32 %p51, %r760, 0
      let p51 : Bool := (scmpi .ne .b r1066 0)
      if p51 then
        -- 3111: mov.u32 %r1736, %tid.x
        let r2042 : BitVec 64 := (sreg ((L.tidOf g).get .x))
        -- 3112: setp.gt.u32 %p77, %r1736, 127
        let p77 : Bool := (scmpi .gt .u r2042 127)
        ⟨.bar 7, setW [(2042, r2042)] d.w, setP [(77, p77)] d.p, d.x⟩
      else
        -- 2115: setp.lt.s32 %p69, %r8, 1
        let p69 : Bool := (scmpi .lt .s (d.w 314) 1)
        if p69 then
          -- 3111: mov.u32 %r1736, %tid.x
          let r2042 : BitVec 64 := (sreg ((L.tidOf g).get .x))
          -- 3112: setp.gt.u32 %p77, %r1736, 127
          let p77 : Bool := (scmpi .gt .u r2042 127)
          ⟨.bar 7, setW [(2042, r2042)] d.w, setP [(77, p77)] d.p, d.x⟩
        else
          tail_2117 L g ⟨d.site, setW [(324, r324)] d.w, d.p, d.x⟩
  else
    -- 1408: setp.lt.s32 %p34, %r8, 1
    let p34 : Bool := (scmpi .lt .s (d.w 314) 1)
    -- 1409: mov.b32 %r1798, 1
    let r2104 : BitVec 64 := (i32 1)
    -- 1410: mov.b32 %r1799, 0
    let r2105 : BitVec 64 := (i32 0)
    if p34 then
      -- 2073: not.pred %p45, %p87
      let p45 : Bool := (!(d.p 87))
      if p45 then
        -- 2076: shl.b32 %r747, %r1799, 3
        let r1053 : BitVec 64 := (shl r2105 3)
        -- 2077: mov.b32 %r748, shared_mem
        let r1054 : BitVec 64 := (sreg L.sharedBase)
        -- 2078: add.s32 %r749, %r748, %r747
        let r1055 : BitVec 64 := (add32 r1054 r1053)
        -- 2079: add.s32 %r741, %r749, 98328
        let r1047 : BitVec 64 := (addi r1055 98328)
        -- 2080: mov.b32 %r742, 10000000
        let r1048 : BitVec 64 := (i32 10000000)
        ⟨.mbarWait 4, setW [(2104, r2104), (2105, r2105), (1054, r1054), (1047, r1047), (1048,
                r1048)] d.w, d.p, d.x⟩
      else
        ⟨.trap 6, d.w, d.p, d.x⟩
    else
      tail_1412 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `mbarWait_1` (1443: `mbarrier.try_wait.parity.shared::cta.b64 P1, [%r3…`). -/
@[expose]
def after_mbarWait_1 (L : Launch) (g : Nat) (d : D) (ok : Bool) : D :=
  if ok then
    if (d.p 88) then
      -- 1452: not.pred %p37, %p1
      let p37 : Bool := (!(d.p 1))
      if p37 then
        if (d.p 2) then
          -- 1457: add.s32 %r411, %r16, %r1797
          let r717 : BitVec 64 := (add32 (d.w 322) (d.w 2103))
          -- 1458: shl.b32 %r482, %r1797, 4
          let r788 : BitVec 64 := (shl (d.w 2103) 4)
          -- 1459: cvt.u32.u64 %r483, %rd2
          let r789 : BitVec 64 := (low32 (d.w 2248))
          -- 1460: add.s32 %r376, %r482, %r483
          let r682 : BitVec 64 := (add32 r788 r789)
          -- 1461: shl.b32 %r484, %r1799, 3
          let r790 : BitVec 64 := (shl (d.w 2105) 3)
          -- 1462: mov.b32 %r485, shared_mem
          let r791 : BitVec 64 := (sreg L.sharedBase)
          -- 1463: add.s32 %r486, %r485, %r484
          let r792 : BitVec 64 := (add32 r791 r790)
          -- 1464: mad.lo.s32 %r487, %r1799, 18040, %r486
          let r793 : BitVec 64 := (mad32 (d.w 2105) (i32 18040) r792)
          -- 1465: add.s32 %r373, %r487, 32768
          let r679 : BitVec 64 := (addi r793 32768)
          -- 1466: add.s32 %r374, %r486, 98304
          let r680 : BitVec 64 := (addi r792 98304)
          -- 1467: mov.u32 %r379, %ctaid.y
          let r685 : BitVec 64 := (sreg ((L.ctaidOf (g / L.block)).get .y))
          -- 1468: mov.b32 %r375, 0
          let r681 : BitVec 64 := (i32 0)
          -- 1469: mov.b64 %rd625, 1152921504606846976
          let r2871 : BitVec 64 := (i64 1152921504606846976)
          ⟨.tensorCopy 16, setW [(717, r717), (682, r682), (791, r791), (793, r793), (679, r679),
                (680, r680), (685, r685), (681, r681), (2871, r2871)] d.w, setP [(37, p37)] d.p,
              d.x⟩
        else
          ⟨.trap 1, d.w, d.p, d.x⟩
      else
        ⟨.trap 0, d.w, d.p, d.x⟩
    else
      -- 1447: mov.b32 %r371, shared_mem
      let r677 : BitVec 64 := (sreg L.sharedBase)
      -- 1448: add.s32 %r372, %r371, %r366
      let r678 : BitVec 64 := (add32 r677 (d.w 672))
      -- 1449: add.s32 %r370, %r372, 98304
      let r676 : BitVec 64 := (addi r678 98304)
      -- 1450: mov.b32 %r369, 17984
      let r675 : BitVec 64 := (i32 17984)
      ⟨.mbarArrive 1, setW [(676, r676), (675, r675)] d.w, d.p, d.x⟩
  else
    ⟨.mbarWait 1, d.w, d.p, d.x⟩

/-- After `mbarArrive_1` (1451: `mbarrier.arrive.expect_tx.shared::cta.b64 _, [%r3…`). -/
@[expose]
def after_mbarArrive_1 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1452: not.pred %p37, %p1
  let p37 : Bool := (!(d.p 1))
  if p37 then
    if (d.p 2) then
      -- 1457: add.s32 %r411, %r16, %r1797
      let r717 : BitVec 64 := (add32 (d.w 322) (d.w 2103))
      -- 1458: shl.b32 %r482, %r1797, 4
      let r788 : BitVec 64 := (shl (d.w 2103) 4)
      -- 1459: cvt.u32.u64 %r483, %rd2
      let r789 : BitVec 64 := (low32 (d.w 2248))
      -- 1460: add.s32 %r376, %r482, %r483
      let r682 : BitVec 64 := (add32 r788 r789)
      -- 1461: shl.b32 %r484, %r1799, 3
      let r790 : BitVec 64 := (shl (d.w 2105) 3)
      -- 1462: mov.b32 %r485, shared_mem
      let r791 : BitVec 64 := (sreg L.sharedBase)
      -- 1463: add.s32 %r486, %r485, %r484
      let r792 : BitVec 64 := (add32 r791 r790)
      -- 1464: mad.lo.s32 %r487, %r1799, 18040, %r486
      let r793 : BitVec 64 := (mad32 (d.w 2105) (i32 18040) r792)
      -- 1465: add.s32 %r373, %r487, 32768
      let r679 : BitVec 64 := (addi r793 32768)
      -- 1466: add.s32 %r374, %r486, 98304
      let r680 : BitVec 64 := (addi r792 98304)
      -- 1467: mov.u32 %r379, %ctaid.y
      let r685 : BitVec 64 := (sreg ((L.ctaidOf (g / L.block)).get .y))
      -- 1468: mov.b32 %r375, 0
      let r681 : BitVec 64 := (i32 0)
      -- 1469: mov.b64 %rd625, 1152921504606846976
      let r2871 : BitVec 64 := (i64 1152921504606846976)
      ⟨.tensorCopy 16, setW [(717, r717), (682, r682), (791, r791), (793, r793), (679, r679), (680,
              r680), (685, r685), (681, r681), (2871, r2871)] d.w, setP [(37, p37)] d.p, d.x⟩
    else
      ⟨.trap 1, d.w, d.p, d.x⟩
  else
    ⟨.trap 0, d.w, d.p, d.x⟩

/-- After `tensorCopy_16` (1470: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_16 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1471: add.s32 %r377, %r487, 33024
  let r683 : BitVec 64 := (addi (d.w 793) 33024)
  -- 1472: shl.b32 %r378, %r15, 3
  let r684 : BitVec 64 := (shl (d.w 321) 3)
  ⟨.tensorCopy 17, setW [(683, r683), (684, r684)] d.w, d.p, d.x⟩

/-- After `tensorCopy_17` (1473: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_17 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1474: add.s32 %r380, %r487, 33280
  let r686 : BitVec 64 := (addi (d.w 793) 33280)
  -- 1475: shl.b32 %r381, %r15, 4
  let r687 : BitVec 64 := (shl (d.w 321) 4)
  ⟨.tensorCopy 18, setW [(686, r686), (687, r687)] d.w, d.p, d.x⟩

/-- After `tensorCopy_18` (1476: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_18 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1477: add.s32 %r382, %r487, 33536
  let r688 : BitVec 64 := (addi (d.w 793) 33536)
  -- 1478: mul.lo.s32 %r383, %r15, 24
  let r689 : BitVec 64 := (mul32 (d.w 321) (i32 24))
  ⟨.tensorCopy 19, setW [(688, r688), (689, r689)] d.w, d.p, d.x⟩

/-- After `tensorCopy_19` (1479: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_19 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1480: add.s32 %r384, %r487, 33792
  let r690 : BitVec 64 := (addi (d.w 793) 33792)
  -- 1481: shl.b32 %r385, %r15, 5
  let r691 : BitVec 64 := (shl (d.w 321) 5)
  ⟨.tensorCopy 20, setW [(690, r690), (691, r691)] d.w, d.p, d.x⟩

/-- After `tensorCopy_20` (1482: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_20 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1483: add.s32 %r386, %r487, 34048
  let r692 : BitVec 64 := (addi (d.w 793) 34048)
  -- 1484: mul.lo.s32 %r387, %r15, 40
  let r693 : BitVec 64 := (mul32 (d.w 321) (i32 40))
  ⟨.tensorCopy 21, setW [(692, r692), (693, r693)] d.w, d.p, d.x⟩

/-- After `tensorCopy_21` (1485: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_21 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1486: add.s32 %r388, %r487, 34304
  let r694 : BitVec 64 := (addi (d.w 793) 34304)
  -- 1487: mul.lo.s32 %r389, %r15, 48
  let r695 : BitVec 64 := (mul32 (d.w 321) (i32 48))
  ⟨.tensorCopy 22, setW [(694, r694), (695, r695)] d.w, d.p, d.x⟩

/-- After `tensorCopy_22` (1488: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_22 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1489: add.s32 %r390, %r487, 34560
  let r696 : BitVec 64 := (addi (d.w 793) 34560)
  -- 1490: mul.lo.s32 %r391, %r15, 56
  let r697 : BitVec 64 := (mul32 (d.w 321) (i32 56))
  ⟨.tensorCopy 23, setW [(696, r696), (697, r697)] d.w, d.p, d.x⟩

/-- After `tensorCopy_23` (1491: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_23 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1492: add.s32 %r392, %r487, 34816
  let r698 : BitVec 64 := (addi (d.w 793) 34816)
  -- 1493: shl.b32 %r393, %r15, 6
  let r699 : BitVec 64 := (shl (d.w 321) 6)
  ⟨.tensorCopy 24, setW [(698, r698), (699, r699)] d.w, d.p, d.x⟩

/-- After `tensorCopy_24` (1494: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_24 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1495: add.s32 %r394, %r487, 35072
  let r700 : BitVec 64 := (addi (d.w 793) 35072)
  -- 1496: mul.lo.s32 %r395, %r15, 72
  let r701 : BitVec 64 := (mul32 (d.w 321) (i32 72))
  ⟨.tensorCopy 25, setW [(700, r700), (701, r701)] d.w, d.p, d.x⟩

/-- After `tensorCopy_25` (1497: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_25 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1498: add.s32 %r396, %r487, 35328
  let r702 : BitVec 64 := (addi (d.w 793) 35328)
  -- 1499: mul.lo.s32 %r397, %r15, 80
  let r703 : BitVec 64 := (mul32 (d.w 321) (i32 80))
  ⟨.tensorCopy 26, setW [(702, r702), (703, r703)] d.w, d.p, d.x⟩

/-- After `tensorCopy_26` (1500: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_26 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1501: add.s32 %r398, %r487, 35584
  let r704 : BitVec 64 := (addi (d.w 793) 35584)
  -- 1502: mul.lo.s32 %r399, %r15, 88
  let r705 : BitVec 64 := (mul32 (d.w 321) (i32 88))
  ⟨.tensorCopy 27, setW [(704, r704), (705, r705)] d.w, d.p, d.x⟩

/-- After `tensorCopy_27` (1503: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_27 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1504: add.s32 %r400, %r487, 35840
  let r706 : BitVec 64 := (addi (d.w 793) 35840)
  -- 1505: mul.lo.s32 %r401, %r15, 96
  let r707 : BitVec 64 := (mul32 (d.w 321) (i32 96))
  ⟨.tensorCopy 28, setW [(706, r706), (707, r707)] d.w, d.p, d.x⟩

/-- After `tensorCopy_28` (1506: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_28 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1507: add.s32 %r402, %r487, 36096
  let r708 : BitVec 64 := (addi (d.w 793) 36096)
  -- 1508: mul.lo.s32 %r403, %r15, 104
  let r709 : BitVec 64 := (mul32 (d.w 321) (i32 104))
  ⟨.tensorCopy 29, setW [(708, r708), (709, r709)] d.w, d.p, d.x⟩

/-- After `tensorCopy_29` (1509: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_29 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1510: add.s32 %r404, %r487, 36352
  let r710 : BitVec 64 := (addi (d.w 793) 36352)
  -- 1511: mul.lo.s32 %r405, %r15, 112
  let r711 : BitVec 64 := (mul32 (d.w 321) (i32 112))
  ⟨.tensorCopy 30, setW [(710, r710), (711, r711)] d.w, d.p, d.x⟩

/-- After `tensorCopy_30` (1512: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_30 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1513: add.s32 %r406, %r487, 36608
  let r712 : BitVec 64 := (addi (d.w 793) 36608)
  -- 1514: mul.lo.s32 %r407, %r15, 120
  let r713 : BitVec 64 := (mul32 (d.w 321) (i32 120))
  ⟨.tensorCopy 31, setW [(712, r712), (713, r713)] d.w, d.p, d.x⟩

/-- After `tensorCopy_31` (1515: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_31 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1516: mad.lo.s32 %r488, %r1784, %r379, %r376
  let r794 : BitVec 64 := (mad32 (d.w 2090) (d.w 685) (d.w 682))
  -- 1517: and.b32 %r409, %r488, -8
  let r715 : BitVec 64 := (andi r794 (-8))
  -- 1518: add.s32 %r408, %r487, 36864
  let r714 : BitVec 64 := (addi (d.w 793) 36864)
  ⟨.tensorCopy 32, setW [(715, r715), (714, r714)] d.w, d.p, d.x⟩

/-- After `tensorCopy_32` (1519: `cp.async.bulk.tensor.1d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_32 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1520: add.s32 %r410, %r487, 36992
  let r716 : BitVec 64 := (addi (d.w 793) 36992)
  ⟨.tensorCopy 33, setW [(716, r716)] d.w, d.p, d.x⟩

/-- After `tensorCopy_33` (1521: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_33 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1522: add.s32 %r412, %r487, 37248
  let r718 : BitVec 64 := (addi (d.w 793) 37248)
  -- 1523: mov.b32 %r413, 8
  let r719 : BitVec 64 := (i32 8)
  ⟨.tensorCopy 34, setW [(718, r718), (719, r719)] d.w, d.p, d.x⟩

/-- After `tensorCopy_34` (1524: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_34 (L : Launch) (g : Nat) (d : D) : D :=
  -- 1525: add.s32 %r414, %r487, 37504
  let r720 : BitVec 64 := (addi (d.w 793) 37504)
  -- 1526: mov.b32 %r415, 16
  let r721 : BitVec 64 := (i32 16)
  ⟨.tensorCopy 35, setW [(720, r720), (721, r721)] d.w, d.p, d.x⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

end

section

/-! # Startup register transitions -/

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

/-- The file after `elect_0` (32: `elect.sync %rx|%px, %r25`) elected lane `ld` and the two
moves
of its scope; `b` says whether this lane is the elected one. The site is unchanged:
the state describes the program counter three after the election. -/
@[expose]
def scope_elect_0 (d : D) (ld : Nat) (b : Bool) : D :=
  -- 33: mov.s32 %r24, 1
  let r330 : BitVec 64 := (sel b (i32 1) (d.w 330))
  -- 34: mov.s32 %r23, %rx
  let r329 : BitVec 64 := (BitVec.ofNat 64 ld)
  ⟨d.site, setW [(3415, (BitVec.ofNat 64 ld)), (330, r330), (329, r329)] d.w, setP [(3416, b)] d.p,
      d.x⟩

/-- After the scope of `elect_0`, from the file `scope_elect_0` gives. -/
@[expose]
def after_elect_0 (L : Launch) (g : Nat) (d : D) : D :=
  -- 35: setp.eq.b32 %p88, %r24, 0
  let p88 : Bool := (scmpi .eq .b (d.w 330) 0)
  -- 36: mov.pred %p85, 0
  let p85 : Bool := false
  -- 37: mov.pred %p83, -1
  let p83 : Bool := true
  -- 38: mov.pred %p84, %p83
  let p84 : Bool := p83
  -- 39: mov.pred %p86, %p85
  let p86 : Bool := p85
  -- 40: mov.pred %p87, %p85
  let p87 : Bool := p85
  ⟨.shfl 0, d.w, setP [(88, p88), (85, p85), (83, p83), (84, p84), (86, p86), (87, p87)] d.p, d.x⟩

/-- After `shfl_0` (48: `shfl.sync.idx.b32 %r29|%p8, %r2, 0, 31, -1`). -/
@[expose]
def after_shfl_0 (L : Launch) (g : Nat) (d : D) (x : BitVec 64) (ok : Bool) : D :=
  -- 49: mov.b32 %r28, -1
  let r334 : BitVec 64 := (i32 (-1))
  -- 50: mov.b32 %r26, 0
  let r332 : BitVec 64 := (i32 0)
  -- 51: mov.b32 %r27, %r26
  let r333 : BitVec 64 := r332
  ⟨.elect 1, setW [(334, r334)] d.w, d.p, d.x⟩

/-- The file after `elect_1` (52: `elect.sync %rx|%px, %r28`) elected lane `ld` and the two
moves
of its scope; `b` says whether this lane is the elected one. The site is unchanged:
the state describes the program counter three after the election. -/
@[expose]
def scope_elect_1 (d : D) (ld : Nat) (b : Bool) : D :=
  -- 53: mov.s32 %r27, 1
  let r333 : BitVec 64 := (sel b (i32 1) (d.w 333))
  -- 54: mov.s32 %r26, %rx
  let r332 : BitVec 64 := (BitVec.ofNat 64 ld)
  ⟨d.site, setW [(3417, (BitVec.ofNat 64 ld)), (333, r333), (332, r332)] d.w, setP [(3418, b)] d.p,
      d.x⟩

/-- After the scope of `elect_1`, from the file `scope_elect_1` gives. -/
@[expose]
def after_elect_1 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.shfl 1, d.w, d.p, d.x⟩

/-- After `shfl_1` (55: `shfl.sync.idx.b32 %r30|%p9, %r2, 0, 31, -1`). -/
@[expose]
def after_shfl_1 (L : Launch) (g : Nat) (d : D) (x : BitVec 64) (ok : Bool) : D :=
  -- 56: setp.ne.b32 %p10, %r30, 0
  let p10 : Bool := (scmpi .ne .b x 0)
  if p10 then
    ⟨.fenceMbarInit 0, d.w, d.p, d.x⟩
  else
    -- 58: mov.b32 %r33, -1
    let r339 : BitVec 64 := (i32 (-1))
    -- 59: mov.b32 %r32, 0
    let r338 : BitVec 64 := (i32 0)
    -- 60: mov.b32 %r31, %r32
    let r337 : BitVec 64 := r338
    ⟨.elect 2, setW [(339, r339), (338, r338)] d.w, d.p, d.x⟩

/-- The file after `elect_2` (61: `elect.sync %rx|%px, %r33`) elected lane `ld` and the two
moves
of its scope; `b` says whether this lane is the elected one. The site is unchanged:
the state describes the program counter three after the election. -/
@[expose]
def scope_elect_2 (d : D) (ld : Nat) (b : Bool) : D :=
  -- 62: mov.s32 %r32, 1
  let r338 : BitVec 64 := (sel b (i32 1) (d.w 338))
  -- 63: mov.s32 %r31, %rx
  let r337 : BitVec 64 := (BitVec.ofNat 64 ld)
  ⟨d.site, setW [(3419, (BitVec.ofNat 64 ld)), (338, r338), (337, r337)] d.w, setP [(3420, b)] d.p,
      d.x⟩

/-- After the scope of `elect_2`, from the file `scope_elect_2` gives. -/
@[expose]
def after_elect_2 (L : Launch) (g : Nat) (d : D) : D :=
  -- 64: setp.eq.b32 %p11, %r32, 0
  let p11 : Bool := (scmpi .eq .b (d.w 338) 0)
  if p11 then
    ⟨.fenceMbarInit 0, d.w, d.p, d.x⟩
  else
    -- 66: mov.b32 %r42, shared_mem
    let r348 : BitVec 64 := (sreg L.sharedBase)
    -- 67: add.s32 %r35, %r42, 98304
    let r341 : BitVec 64 := (addi r348 98304)
    -- 68: mov.b32 %r34, 1
    let r340 : BitVec 64 := (i32 1)
    ⟨.mbarInit 0, setW [(348, r348), (341, r341), (340, r340)] d.w, d.p, d.x⟩

/-- After `mbarInit_0` (69: `mbarrier.init.shared::cta.b64 [%r35], %r34`). -/
@[expose]
def after_mbarInit_0 (L : Launch) (g : Nat) (d : D) : D :=
  -- 70: add.s32 %r37, %r42, 98328
  let r343 : BitVec 64 := (addi (d.w 348) 98328)
  -- 71: mov.b32 %r36, 128
  let r342 : BitVec 64 := (i32 128)
  ⟨.mbarInit 1, setW [(343, r343), (342, r342)] d.w, d.p, d.x⟩

/-- After `mbarInit_1` (72: `mbarrier.init.shared::cta.b64 [%r37], %r36`). -/
@[expose]
def after_mbarInit_1 (L : Launch) (g : Nat) (d : D) : D :=
  -- 73: add.s32 %r38, %r42, 98312
  let r344 : BitVec 64 := (addi (d.w 348) 98312)
  ⟨.mbarInit 2, setW [(344, r344)] d.w, d.p, d.x⟩

/-- After `mbarInit_2` (74: `mbarrier.init.shared::cta.b64 [%r38], %r34`). -/
@[expose]
def after_mbarInit_2 (L : Launch) (g : Nat) (d : D) : D :=
  -- 75: add.s32 %r39, %r42, 98336
  let r345 : BitVec 64 := (addi (d.w 348) 98336)
  ⟨.mbarInit 3, setW [(345, r345)] d.w, d.p, d.x⟩

/-- After `mbarInit_3` (76: `mbarrier.init.shared::cta.b64 [%r39], %r36`). -/
@[expose]
def after_mbarInit_3 (L : Launch) (g : Nat) (d : D) : D :=
  -- 77: add.s32 %r40, %r42, 98320
  let r346 : BitVec 64 := (addi (d.w 348) 98320)
  ⟨.mbarInit 4, setW [(346, r346)] d.w, d.p, d.x⟩

/-- After `mbarInit_4` (78: `mbarrier.init.shared::cta.b64 [%r40], %r34`). -/
@[expose]
def after_mbarInit_4 (L : Launch) (g : Nat) (d : D) : D :=
  -- 79: add.s32 %r41, %r42, 98344
  let r347 : BitVec 64 := (addi (d.w 348) 98344)
  ⟨.mbarInit 5, setW [(347, r347)] d.w, d.p, d.x⟩

/-- After `mbarInit_5` (80: `mbarrier.init.shared::cta.b64 [%r41], %r36`). -/
@[expose]
def after_mbarInit_5 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.fenceMbarInit 0, d.w, d.p, d.x⟩

/-- After `fenceMbarInit_0` (81: `fence.mbarrier_init.release.cluster `). -/
@[expose]
def after_fenceMbarInit_0 (L : Launch) (g : Nat) (d : D) : D :=
  -- 82: mov.u32 %r43, %cluster_ctaid.x
  let r349 : BitVec 64 := (sreg ((L.clusterCtaidOf (g / L.block)).get .x))
  -- 83: mov.u32 %r44, %cluster_ctaid.y
  let r350 : BitVec 64 := (sreg ((L.clusterCtaidOf (g / L.block)).get .y))
  -- 84: mov.u32 %r45, %cluster_ctaid.z
  let r351 : BitVec 64 := (sreg ((L.clusterCtaidOf (g / L.block)).get .z))
  ⟨.bar 0, d.w, d.p, d.x⟩

/-- After `bar_0` (85: `bar.sync 0`). -/
@[expose]
def after_bar_0 (L : Launch) (g : Nat) (d : D) : D :=
  -- 86: mov.u32 %r46, %cluster_ctarank
  let r352 : BitVec 64 := (sreg (L.rankOfCta (g / L.block)))
  ⟨.shfl 2, setW [(352, r352)] d.w, d.p, d.x⟩

/-- After `shfl_2` (87: `shfl.sync.idx.b32 %r47|%p12, %r2, 0, 31, -1`). -/
@[expose]
def after_shfl_2 (L : Launch) (g : Nat) (d : D) (x : BitVec 64) (ok : Bool) : D :=
  -- 88: setp.ne.b32 %p13, %r47, 0
  let p13 : Bool := (scmpi .ne .b x 0)
  if p13 then
    ⟨.fenceMbarInit 1, d.w, d.p, d.x⟩
  else
    -- 90: mov.b32 %r50, -1
    let r356 : BitVec 64 := (i32 (-1))
    -- 91: mov.b32 %r48, 0
    let r354 : BitVec 64 := (i32 0)
    -- 92: mov.b32 %r49, %r48
    let r355 : BitVec 64 := r354
    ⟨.elect 3, setW [(356, r356), (355, r355)] d.w, d.p, d.x⟩

/-- The file after `elect_3` (93: `elect.sync %rx|%px, %r50`) elected lane `ld` and the two
moves
of its scope; `b` says whether this lane is the elected one. The site is unchanged:
the state describes the program counter three after the election. -/
@[expose]
def scope_elect_3 (d : D) (ld : Nat) (b : Bool) : D :=
  -- 94: mov.s32 %r49, 1
  let r355 : BitVec 64 := (sel b (i32 1) (d.w 355))
  -- 95: mov.s32 %r48, %rx
  let r354 : BitVec 64 := (BitVec.ofNat 64 ld)
  ⟨d.site, setW [(3421, (BitVec.ofNat 64 ld)), (355, r355), (354, r354)] d.w, setP [(3422, b)] d.p,
      d.x⟩

/-- After the scope of `elect_3`, from the file `scope_elect_3` gives. -/
@[expose]
def after_elect_3 (L : Launch) (g : Nat) (d : D) : D :=
  -- 96: setp.eq.b32 %p14, %r49, 0
  let p14 : Bool := (scmpi .eq .b (d.w 355) 0)
  if p14 then
    ⟨.fenceMbarInit 1, d.w, d.p, d.x⟩
  else
    -- 98: mov.b32 %r57, shared_mem
    let r363 : BitVec 64 := (sreg L.sharedBase)
    -- 99: add.s32 %r52, %r57, 98352
    let r358 : BitVec 64 := (addi r363 98352)
    -- 100: mov.b32 %r51, 128
    let r357 : BitVec 64 := (i32 128)
    ⟨.mbarInit 6, setW [(363, r363), (358, r358), (357, r357)] d.w, d.p, d.x⟩

/-- After `mbarInit_6` (101: `mbarrier.init.shared::cta.b64 [%r52], %r51`). -/
@[expose]
def after_mbarInit_6 (L : Launch) (g : Nat) (d : D) : D :=
  -- 102: add.s32 %r54, %r57, 98368
  let r360 : BitVec 64 := (addi (d.w 363) 98368)
  -- 103: mov.b32 %r53, 1
  let r359 : BitVec 64 := (i32 1)
  ⟨.mbarInit 7, setW [(360, r360), (359, r359)] d.w, d.p, d.x⟩

/-- After `mbarInit_7` (104: `mbarrier.init.shared::cta.b64 [%r54], %r53`). -/
@[expose]
def after_mbarInit_7 (L : Launch) (g : Nat) (d : D) : D :=
  -- 105: add.s32 %r55, %r57, 98360
  let r361 : BitVec 64 := (addi (d.w 363) 98360)
  ⟨.mbarInit 8, setW [(361, r361)] d.w, d.p, d.x⟩

/-- After `mbarInit_8` (106: `mbarrier.init.shared::cta.b64 [%r55], %r51`). -/
@[expose]
def after_mbarInit_8 (L : Launch) (g : Nat) (d : D) : D :=
  -- 107: add.s32 %r56, %r57, 98376
  let r362 : BitVec 64 := (addi (d.w 363) 98376)
  ⟨.mbarInit 9, setW [(362, r362)] d.w, d.p, d.x⟩

/-- After `mbarInit_9` (108: `mbarrier.init.shared::cta.b64 [%r56], %r53`). -/
@[expose]
def after_mbarInit_9 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.fenceMbarInit 1, d.w, d.p, d.x⟩

/-- After `fenceMbarInit_1` (109: `fence.mbarrier_init.release.cluster `). -/
@[expose]
def after_fenceMbarInit_1 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.bar 1, d.w, d.p, d.x⟩

/-- After `bar_1` (110: `bar.sync 0`). -/
@[expose]
def after_bar_1 (L : Launch) (g : Nat) (d : D) : D :=
  -- 111: mov.u32 %r3, %ctaid.x
  let r309 : BitVec 64 := (sreg ((L.ctaidOf (g / L.block)).get .x))
  -- 112: mov.u32 %r4, %ctaid.y
  let r310 : BitVec 64 := (sreg ((L.ctaidOf (g / L.block)).get .y))
  -- 113: mul.wide.u32 %rd17, %r3, 8
  let r2263 : BitVec 64 := (mulWide .u r309 8)
  -- 114: add.s64 %rd18, %rd1, %rd17
  let r2264 : BitVec 64 := (add64 (d.w 2247) r2263)
  ⟨.load 0, setW [(309, r309), (310, r310), (2264, r2264)] d.w, d.p, d.x⟩

/-- After `load_0` (115: `ld.global.b64 %rd2, [%rd18]`). -/
@[expose]
def after_load_0 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  ⟨.load 1, setW [(2248, y)] d.w, d.p, d.x⟩

/-- After `load_1` (116: `ld.global.b64 %rd3, [%rd18+8]`). -/
@[expose]
def after_load_1 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  -- 117: setp.eq.b32 %p15, %r3, 0
  let p15 : Bool := (scmpi .eq .b (d.w 309) 0)
  -- 118: mov.b32 %r1793, 0
  let r2099 : BitVec 64 := (i32 0)
  if p15 then
    -- 301: cvt.u32.u64 %r182, %rd2
    let r488 : BitVec 64 := (low32 (d.w 2248))
    -- 302: cvt.u32.u64 %r183, %rd3
    let r489 : BitVec 64 := (low32 y)
    -- 303: sub.s32 %r8, %r183, %r182
    let r314 : BitVec 64 := (sub32 r489 r488)
    -- 304: add.s32 %r184, %r8, 15
    let r490 : BitVec 64 := (addi r314 15)
    -- 305: shr.s32 %r185, %r184, 31
    let r491 : BitVec 64 := (shrs r490 31)
    -- 306: shr.u32 %r186, %r185, 28
    let r492 : BitVec 64 := (shru r491 28)
    -- 307: add.s32 %r187, %r184, %r186
    let r493 : BitVec 64 := (add32 r490 r492)
    -- 308: shr.s32 %r9, %r187, 4
    let r315 : BitVec 64 := (shrs r493 4)
    -- 309: mov.b32 %r181, -1
    let r487 : BitVec 64 := (i32 (-1))
    -- 310: mov.b32 %r179, 0
    let r485 : BitVec 64 := (i32 0)
    -- 311: mov.b32 %r180, %r179
    let r486 : BitVec 64 := r485
    ⟨.elect 4, setW [(2099, r2099), (314, r314), (315, r315), (487, r487), (486, r486)] d.w, d.p,
        d.x⟩
  else
    -- 120: and.b32 %r5, %r3, 7
    let r311 : BitVec 64 := (andi (d.w 309) 7)
    -- 121: setp.lt.u32 %p16, %r3, 8
    let p16 : Bool := (scmpi .lt .u (d.w 309) 8)
    -- 122: mov.b32 %r1792, 0
    let r2098 : BitVec 64 := (i32 0)
    -- 123: mov.b32 %r1793, %r1792
    let r2099 : BitVec 64 := r2098
    if p16 then
      -- 210: and.b32 %r7, %r3, 3
      let r313 : BitVec 64 := (andi (d.w 309) 3)
      -- 211: setp.lt.u32 %p19, %r5, 4
      let p19 : Bool := (scmpi .lt .u r311 4)
      if p19 then
        -- 256: setp.ne.b32 %p21, %r7, 1
        let p21 : Bool := (scmpi .ne .b r313 1)
        if p21 then
          -- 262: mul.wide.u32 %rd35, %r1792, 8
          let r2281 : BitVec 64 := (mulWide .u r2098 8)
          -- 263: add.s64 %rd36, %rd1, %rd35
          let r2282 : BitVec 64 := (add64 (d.w 2247) r2281)
          ⟨.load 17, setW [(2249, y), (2098, r2098), (2099, r2099), (2282, r2282)] d.w, d.p, d.x⟩
        else
          -- 258: mul.wide.u32 %rd39, %r1792, 8
          let r2285 : BitVec 64 := (mulWide .u r2098 8)
          -- 259: add.s64 %rd40, %rd1, %rd39
          let r2286 : BitVec 64 := (add64 (d.w 2247) r2285)
          ⟨.load 16, setW [(2249, y), (2098, r2098), (2099, r2099), (2286, r2286)] d.w, d.p, d.x⟩
      else
        -- 213: mul.wide.u32 %rd28, %r1792, 8
        let r2274 : BitVec 64 := (mulWide .u r2098 8)
        -- 214: add.s64 %rd29, %rd1, %rd28
        let r2275 : BitVec 64 := (add64 (d.w 2247) r2274)
        ⟨.load 11, setW [(2249, y), (2098, r2098), (2099, r2099), (313, r313), (2275, r2275)] d.w,
            d.p, d.x⟩
    else
      -- 125: and.b32 %r6, %r3, 2147483640
      let r312 : BitVec 64 := (andi (d.w 309) 2147483640)
      ⟨.load 2, setW [(2249, y), (311, r311), (2099, r2099), (312, r312)] d.w, d.p, d.x⟩

/-- After `load_2` (126: `ld.global.b64 %rd1166, [%rd1]`). -/
@[expose]
def after_load_2 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  -- 127: mov.b32 %r1792, 0
  let r2098 : BitVec 64 := (i32 0)
  -- 128: mov.b32 %r1791, %r1792
  let r2097 : BitVec 64 := r2098
  -- 129: mul.wide.u32 %rd19, %r1792, 8
  let r2265 : BitVec 64 := (mulWide .u r2098 8)
  -- 130: add.s64 %rd20, %rd1, %rd19
  let r2266 : BitVec 64 := (add64 (d.w 2247) r2265)
  ⟨.load 3, setW [(3412, y), (2098, r2098), (2097, r2097), (2266, r2266)] d.w, d.p, d.x⟩

/-- After `load_3` (131: `ld.global.b64 %rd21, [%rd20+8]`). -/
@[expose]
def after_load_3 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  -- 132: cvt.u32.u64 %r58, %rd21
  let r364 : BitVec 64 := (low32 y)
  -- 133: cvt.u32.u64 %r59, %rd1166
  let r365 : BitVec 64 := (low32 (d.w 3412))
  -- 134: sub.s32 %r60, %r58, %r59
  let r366 : BitVec 64 := (sub32 r364 r365)
  -- 135: add.s32 %r61, %r60, 15
  let r367 : BitVec 64 := (addi r366 15)
  -- 136: shr.s32 %r62, %r61, 31
  let r368 : BitVec 64 := (shrs r367 31)
  -- 137: shr.u32 %r63, %r62, 28
  let r369 : BitVec 64 := (shru r368 28)
  -- 138: add.s32 %r64, %r61, %r63
  let r370 : BitVec 64 := (add32 r367 r369)
  -- 139: shr.s32 %r65, %r64, 4
  let r371 : BitVec 64 := (shrs r370 4)
  -- 140: add.s32 %r66, %r65, %r1793
  let r372 : BitVec 64 := (add32 r371 (d.w 2099))
  ⟨.load 4, setW [(364, r364), (372, r372)] d.w, d.p, d.x⟩

/-- After `load_4` (141: `ld.global.b64 %rd22, [%rd20+16]`). -/
@[expose]
def after_load_4 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  -- 142: cvt.u32.u64 %r67, %rd22
  let r373 : BitVec 64 := (low32 y)
  -- 143: sub.s32 %r68, %r67, %r58
  let r374 : BitVec 64 := (sub32 r373 (d.w 364))
  -- 144: add.s32 %r69, %r68, 15
  let r375 : BitVec 64 := (addi r374 15)
  -- 145: shr.s32 %r70, %r69, 31
  let r376 : BitVec 64 := (shrs r375 31)
  -- 146: shr.u32 %r71, %r70, 28
  let r377 : BitVec 64 := (shru r376 28)
  -- 147: add.s32 %r72, %r69, %r71
  let r378 : BitVec 64 := (add32 r375 r377)
  -- 148: shr.s32 %r73, %r72, 4
  let r379 : BitVec 64 := (shrs r378 4)
  -- 149: add.s32 %r74, %r73, %r66
  let r380 : BitVec 64 := (add32 r379 (d.w 372))
  ⟨.load 5, setW [(373, r373), (380, r380)] d.w, d.p, d.x⟩

/-- After `load_5` (150: `ld.global.b64 %rd23, [%rd20+24]`). -/
@[expose]
def after_load_5 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  -- 151: cvt.u32.u64 %r75, %rd23
  let r381 : BitVec 64 := (low32 y)
  -- 152: sub.s32 %r76, %r75, %r67
  let r382 : BitVec 64 := (sub32 r381 (d.w 373))
  -- 153: add.s32 %r77, %r76, 15
  let r383 : BitVec 64 := (addi r382 15)
  -- 154: shr.s32 %r78, %r77, 31
  let r384 : BitVec 64 := (shrs r383 31)
  -- 155: shr.u32 %r79, %r78, 28
  let r385 : BitVec 64 := (shru r384 28)
  -- 156: add.s32 %r80, %r77, %r79
  let r386 : BitVec 64 := (add32 r383 r385)
  -- 157: shr.s32 %r81, %r80, 4
  let r387 : BitVec 64 := (shrs r386 4)
  -- 158: add.s32 %r82, %r81, %r74
  let r388 : BitVec 64 := (add32 r387 (d.w 380))
  ⟨.load 6, setW [(381, r381), (388, r388)] d.w, d.p, d.x⟩

/-- After `load_6` (159: `ld.global.b64 %rd24, [%rd20+32]`). -/
@[expose]
def after_load_6 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  -- 160: cvt.u32.u64 %r83, %rd24
  let r389 : BitVec 64 := (low32 y)
  -- 161: sub.s32 %r84, %r83, %r75
  let r390 : BitVec 64 := (sub32 r389 (d.w 381))
  -- 162: add.s32 %r85, %r84, 15
  let r391 : BitVec 64 := (addi r390 15)
  -- 163: shr.s32 %r86, %r85, 31
  let r392 : BitVec 64 := (shrs r391 31)
  -- 164: shr.u32 %r87, %r86, 28
  let r393 : BitVec 64 := (shru r392 28)
  -- 165: add.s32 %r88, %r85, %r87
  let r394 : BitVec 64 := (add32 r391 r393)
  -- 166: shr.s32 %r89, %r88, 4
  let r395 : BitVec 64 := (shrs r394 4)
  -- 167: add.s32 %r90, %r89, %r82
  let r396 : BitVec 64 := (add32 r395 (d.w 388))
  ⟨.load 7, setW [(389, r389), (396, r396)] d.w, d.p, d.x⟩

/-- After `load_7` (168: `ld.global.b64 %rd25, [%rd20+40]`). -/
@[expose]
def after_load_7 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  -- 169: cvt.u32.u64 %r91, %rd25
  let r397 : BitVec 64 := (low32 y)
  -- 170: sub.s32 %r92, %r91, %r83
  let r398 : BitVec 64 := (sub32 r397 (d.w 389))
  -- 171: add.s32 %r93, %r92, 15
  let r399 : BitVec 64 := (addi r398 15)
  -- 172: shr.s32 %r94, %r93, 31
  let r400 : BitVec 64 := (shrs r399 31)
  -- 173: shr.u32 %r95, %r94, 28
  let r401 : BitVec 64 := (shru r400 28)
  -- 174: add.s32 %r96, %r93, %r95
  let r402 : BitVec 64 := (add32 r399 r401)
  -- 175: shr.s32 %r97, %r96, 4
  let r403 : BitVec 64 := (shrs r402 4)
  -- 176: add.s32 %r98, %r97, %r90
  let r404 : BitVec 64 := (add32 r403 (d.w 396))
  ⟨.load 8, setW [(397, r397), (404, r404)] d.w, d.p, d.x⟩

/-- After `load_8` (177: `ld.global.b64 %rd26, [%rd20+48]`). -/
@[expose]
def after_load_8 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  -- 178: cvt.u32.u64 %r99, %rd26
  let r405 : BitVec 64 := (low32 y)
  -- 179: sub.s32 %r100, %r99, %r91
  let r406 : BitVec 64 := (sub32 r405 (d.w 397))
  -- 180: add.s32 %r101, %r100, 15
  let r407 : BitVec 64 := (addi r406 15)
  -- 181: shr.s32 %r102, %r101, 31
  let r408 : BitVec 64 := (shrs r407 31)
  -- 182: shr.u32 %r103, %r102, 28
  let r409 : BitVec 64 := (shru r408 28)
  -- 183: add.s32 %r104, %r101, %r103
  let r410 : BitVec 64 := (add32 r407 r409)
  -- 184: shr.s32 %r105, %r104, 4
  let r411 : BitVec 64 := (shrs r410 4)
  -- 185: add.s32 %r106, %r105, %r98
  let r412 : BitVec 64 := (add32 r411 (d.w 404))
  ⟨.load 9, setW [(405, r405), (412, r412)] d.w, d.p, d.x⟩

/-- After `load_9` (186: `ld.global.b64 %rd27, [%rd20+56]`). -/
@[expose]
def after_load_9 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  -- 187: cvt.u32.u64 %r107, %rd27
  let r413 : BitVec 64 := (low32 y)
  -- 188: sub.s32 %r108, %r107, %r99
  let r414 : BitVec 64 := (sub32 r413 (d.w 405))
  -- 189: add.s32 %r109, %r108, 15
  let r415 : BitVec 64 := (addi r414 15)
  -- 190: shr.s32 %r110, %r109, 31
  let r416 : BitVec 64 := (shrs r415 31)
  -- 191: shr.u32 %r111, %r110, 28
  let r417 : BitVec 64 := (shru r416 28)
  -- 192: add.s32 %r112, %r109, %r111
  let r418 : BitVec 64 := (add32 r415 r417)
  -- 193: shr.s32 %r113, %r112, 4
  let r419 : BitVec 64 := (shrs r418 4)
  -- 194: add.s32 %r114, %r113, %r106
  let r420 : BitVec 64 := (add32 r419 (d.w 412))
  -- 195: add.s32 %r1792, %r1792, 8
  let r2098 : BitVec 64 := (addi (d.w 2098) 8)
  ⟨.load 10, setW [(413, r413), (420, r420), (2098, r2098)] d.w, d.p, d.x⟩

/-- After `load_10` (196: `ld.global.b64 %rd1166, [%rd20+64]`). -/
@[expose]
def after_load_10 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  -- 197: cvt.u32.u64 %r115, %rd1166
  let r421 : BitVec 64 := (low32 y)
  -- 198: sub.s32 %r116, %r115, %r107
  let r422 : BitVec 64 := (sub32 r421 (d.w 413))
  -- 199: add.s32 %r117, %r116, 15
  let r423 : BitVec 64 := (addi r422 15)
  -- 200: shr.s32 %r118, %r117, 31
  let r424 : BitVec 64 := (shrs r423 31)
  -- 201: shr.u32 %r119, %r118, 28
  let r425 : BitVec 64 := (shru r424 28)
  -- 202: add.s32 %r120, %r117, %r119
  let r426 : BitVec 64 := (add32 r423 r425)
  -- 203: shr.s32 %r121, %r120, 4
  let r427 : BitVec 64 := (shrs r426 4)
  -- 204: add.s32 %r1793, %r121, %r114
  let r2099 : BitVec 64 := (add32 r427 (d.w 420))
  -- 205: add.s32 %r1791, %r1791, 8
  let r2097 : BitVec 64 := (addi (d.w 2097) 8)
  -- 206: setp.ne.b32 %p17, %r1791, %r6
  let p17 : Bool := (scmp .ne .b r2097 (d.w 312))
  if p17 then
    -- 129: mul.wide.u32 %rd19, %r1792, 8
    let r2265 : BitVec 64 := (mulWide .u (d.w 2098) 8)
    -- 130: add.s64 %rd20, %rd1, %rd19
    let r2266 : BitVec 64 := (add64 (d.w 2247) r2265)
    ⟨.load 3, setW [(3412, y), (2099, r2099), (2097, r2097), (2266, r2266)] d.w, d.p, d.x⟩
  else
    -- 208: setp.eq.b32 %p18, %r5, 0
    let p18 : Bool := (scmpi .eq .b (d.w 311) 0)
    if p18 then
      -- 301: cvt.u32.u64 %r182, %rd2
      let r488 : BitVec 64 := (low32 (d.w 2248))
      -- 302: cvt.u32.u64 %r183, %rd3
      let r489 : BitVec 64 := (low32 (d.w 2249))
      -- 303: sub.s32 %r8, %r183, %r182
      let r314 : BitVec 64 := (sub32 r489 r488)
      -- 304: add.s32 %r184, %r8, 15
      let r490 : BitVec 64 := (addi r314 15)
      -- 305: shr.s32 %r185, %r184, 31
      let r491 : BitVec 64 := (shrs r490 31)
      -- 306: shr.u32 %r186, %r185, 28
      let r492 : BitVec 64 := (shru r491 28)
      -- 307: add.s32 %r187, %r184, %r186
      let r493 : BitVec 64 := (add32 r490 r492)
      -- 308: shr.s32 %r9, %r187, 4
      let r315 : BitVec 64 := (shrs r493 4)
      -- 309: mov.b32 %r181, -1
      let r487 : BitVec 64 := (i32 (-1))
      -- 310: mov.b32 %r179, 0
      let r485 : BitVec 64 := (i32 0)
      -- 311: mov.b32 %r180, %r179
      let r486 : BitVec 64 := r485
      ⟨.elect 4, setW [(2099, r2099), (314, r314), (315, r315), (487, r487), (486, r486)] d.w, d.p,
          d.x⟩
    else
      -- 210: and.b32 %r7, %r3, 3
      let r313 : BitVec 64 := (andi (d.w 309) 3)
      -- 211: setp.lt.u32 %p19, %r5, 4
      let p19 : Bool := (scmpi .lt .u (d.w 311) 4)
      if p19 then
        -- 256: setp.ne.b32 %p21, %r7, 1
        let p21 : Bool := (scmpi .ne .b r313 1)
        if p21 then
          -- 262: mul.wide.u32 %rd35, %r1792, 8
          let r2281 : BitVec 64 := (mulWide .u (d.w 2098) 8)
          -- 263: add.s64 %rd36, %rd1, %rd35
          let r2282 : BitVec 64 := (add64 (d.w 2247) r2281)
          ⟨.load 17, setW [(2099, r2099), (2282, r2282)] d.w, d.p, d.x⟩
        else
          -- 258: mul.wide.u32 %rd39, %r1792, 8
          let r2285 : BitVec 64 := (mulWide .u (d.w 2098) 8)
          -- 259: add.s64 %rd40, %rd1, %rd39
          let r2286 : BitVec 64 := (add64 (d.w 2247) r2285)
          ⟨.load 16, setW [(2099, r2099), (2286, r2286)] d.w, d.p, d.x⟩
      else
        -- 213: mul.wide.u32 %rd28, %r1792, 8
        let r2274 : BitVec 64 := (mulWide .u (d.w 2098) 8)
        -- 214: add.s64 %rd29, %rd1, %rd28
        let r2275 : BitVec 64 := (add64 (d.w 2247) r2274)
        ⟨.load 11, setW [(2099, r2099), (313, r313), (2275, r2275)] d.w, d.p, d.x⟩

/-- After `load_11` (215: `ld.global.b64 %rd30, [%rd29+8]`). -/
@[expose]
def after_load_11 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  ⟨.load 12, setW [(2276, y)] d.w, d.p, d.x⟩

/-- After `load_12` (216: `ld.global.b64 %rd31, [%rd29]`). -/
@[expose]
def after_load_12 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  -- 217: cvt.u32.u64 %r122, %rd31
  let r428 : BitVec 64 := (low32 y)
  -- 218: cvt.u32.u64 %r123, %rd30
  let r429 : BitVec 64 := (low32 (d.w 2276))
  -- 219: sub.s32 %r124, %r123, %r122
  let r430 : BitVec 64 := (sub32 r429 r428)
  -- 220: add.s32 %r125, %r124, 15
  let r431 : BitVec 64 := (addi r430 15)
  -- 221: shr.s32 %r126, %r125, 31
  let r432 : BitVec 64 := (shrs r431 31)
  -- 222: shr.u32 %r127, %r126, 28
  let r433 : BitVec 64 := (shru r432 28)
  -- 223: add.s32 %r128, %r125, %r127
  let r434 : BitVec 64 := (add32 r431 r433)
  -- 224: shr.s32 %r129, %r128, 4
  let r435 : BitVec 64 := (shrs r434 4)
  -- 225: add.s32 %r130, %r129, %r1793
  let r436 : BitVec 64 := (add32 r435 (d.w 2099))
  ⟨.load 13, setW [(429, r429), (436, r436)] d.w, d.p, d.x⟩

/-- After `load_13` (226: `ld.global.b64 %rd32, [%rd29+16]`). -/
@[expose]
def after_load_13 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  -- 227: cvt.u32.u64 %r131, %rd32
  let r437 : BitVec 64 := (low32 y)
  -- 228: sub.s32 %r132, %r131, %r123
  let r438 : BitVec 64 := (sub32 r437 (d.w 429))
  -- 229: add.s32 %r133, %r132, 15
  let r439 : BitVec 64 := (addi r438 15)
  -- 230: shr.s32 %r134, %r133, 31
  let r440 : BitVec 64 := (shrs r439 31)
  -- 231: shr.u32 %r135, %r134, 28
  let r441 : BitVec 64 := (shru r440 28)
  -- 232: add.s32 %r136, %r133, %r135
  let r442 : BitVec 64 := (add32 r439 r441)
  -- 233: shr.s32 %r137, %r136, 4
  let r443 : BitVec 64 := (shrs r442 4)
  -- 234: add.s32 %r138, %r137, %r130
  let r444 : BitVec 64 := (add32 r443 (d.w 436))
  ⟨.load 14, setW [(437, r437), (444, r444)] d.w, d.p, d.x⟩

/-- After `load_14` (235: `ld.global.b64 %rd33, [%rd29+24]`). -/
@[expose]
def after_load_14 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  -- 236: cvt.u32.u64 %r139, %rd33
  let r445 : BitVec 64 := (low32 y)
  -- 237: sub.s32 %r140, %r139, %r131
  let r446 : BitVec 64 := (sub32 r445 (d.w 437))
  -- 238: add.s32 %r141, %r140, 15
  let r447 : BitVec 64 := (addi r446 15)
  -- 239: shr.s32 %r142, %r141, 31
  let r448 : BitVec 64 := (shrs r447 31)
  -- 240: shr.u32 %r143, %r142, 28
  let r449 : BitVec 64 := (shru r448 28)
  -- 241: add.s32 %r144, %r141, %r143
  let r450 : BitVec 64 := (add32 r447 r449)
  -- 242: shr.s32 %r145, %r144, 4
  let r451 : BitVec 64 := (shrs r450 4)
  -- 243: add.s32 %r146, %r145, %r138
  let r452 : BitVec 64 := (add32 r451 (d.w 444))
  -- 244: add.s32 %r1792, %r1792, 4
  let r2098 : BitVec 64 := (addi (d.w 2098) 4)
  ⟨.load 15, setW [(445, r445), (452, r452), (2098, r2098)] d.w, d.p, d.x⟩

/-- After `load_15` (245: `ld.global.b64 %rd34, [%rd29+32]`). -/
@[expose]
def after_load_15 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  -- 246: cvt.u32.u64 %r147, %rd34
  let r453 : BitVec 64 := (low32 y)
  -- 247: sub.s32 %r148, %r147, %r139
  let r454 : BitVec 64 := (sub32 r453 (d.w 445))
  -- 248: add.s32 %r149, %r148, 15
  let r455 : BitVec 64 := (addi r454 15)
  -- 249: shr.s32 %r150, %r149, 31
  let r456 : BitVec 64 := (shrs r455 31)
  -- 250: shr.u32 %r151, %r150, 28
  let r457 : BitVec 64 := (shru r456 28)
  -- 251: add.s32 %r152, %r149, %r151
  let r458 : BitVec 64 := (add32 r455 r457)
  -- 252: shr.s32 %r153, %r152, 4
  let r459 : BitVec 64 := (shrs r458 4)
  -- 253: add.s32 %r1793, %r153, %r146
  let r2099 : BitVec 64 := (add32 r459 (d.w 452))
  -- 254: setp.eq.b32 %p20, %r7, 0
  let p20 : Bool := (scmpi .eq .b (d.w 313) 0)
  if p20 then
    -- 301: cvt.u32.u64 %r182, %rd2
    let r488 : BitVec 64 := (low32 (d.w 2248))
    -- 302: cvt.u32.u64 %r183, %rd3
    let r489 : BitVec 64 := (low32 (d.w 2249))
    -- 303: sub.s32 %r8, %r183, %r182
    let r314 : BitVec 64 := (sub32 r489 r488)
    -- 304: add.s32 %r184, %r8, 15
    let r490 : BitVec 64 := (addi r314 15)
    -- 305: shr.s32 %r185, %r184, 31
    let r491 : BitVec 64 := (shrs r490 31)
    -- 306: shr.u32 %r186, %r185, 28
    let r492 : BitVec 64 := (shru r491 28)
    -- 307: add.s32 %r187, %r184, %r186
    let r493 : BitVec 64 := (add32 r490 r492)
    -- 308: shr.s32 %r9, %r187, 4
    let r315 : BitVec 64 := (shrs r493 4)
    -- 309: mov.b32 %r181, -1
    let r487 : BitVec 64 := (i32 (-1))
    -- 310: mov.b32 %r179, 0
    let r485 : BitVec 64 := (i32 0)
    -- 311: mov.b32 %r180, %r179
    let r486 : BitVec 64 := r485
    ⟨.elect 4, setW [(2099, r2099), (314, r314), (315, r315), (487, r487), (486, r486)] d.w, d.p,
        d.x⟩
  else
    -- 256: setp.ne.b32 %p21, %r7, 1
    let p21 : Bool := (scmpi .ne .b (d.w 313) 1)
    if p21 then
      -- 262: mul.wide.u32 %rd35, %r1792, 8
      let r2281 : BitVec 64 := (mulWide .u (d.w 2098) 8)
      -- 263: add.s64 %rd36, %rd1, %rd35
      let r2282 : BitVec 64 := (add64 (d.w 2247) r2281)
      ⟨.load 17, setW [(2099, r2099), (2282, r2282)] d.w, d.p, d.x⟩
    else
      -- 258: mul.wide.u32 %rd39, %r1792, 8
      let r2285 : BitVec 64 := (mulWide .u (d.w 2098) 8)
      -- 259: add.s64 %rd40, %rd1, %rd39
      let r2286 : BitVec 64 := (add64 (d.w 2247) r2285)
      ⟨.load 16, setW [(2099, r2099), (2286, r2286)] d.w, d.p, d.x⟩

/-- After `load_16` (260: `ld.global.b64 %rd1167, [%rd40]`). -/
@[expose]
def after_load_16 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  -- 289: mul.wide.u32 %rd41, %r1792, 8
  let r2287 : BitVec 64 := (mulWide .u (d.w 2098) 8)
  -- 290: add.s64 %rd42, %rd1, %rd41
  let r2288 : BitVec 64 := (add64 (d.w 2247) r2287)
  ⟨.load 20, setW [(3413, y), (2288, r2288)] d.w, d.p, d.x⟩

/-- After `load_17` (264: `ld.global.b64 %rd37, [%rd36+8]`). -/
@[expose]
def after_load_17 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  ⟨.load 18, setW [(2283, y)] d.w, d.p, d.x⟩

/-- After `load_18` (265: `ld.global.b64 %rd38, [%rd36]`). -/
@[expose]
def after_load_18 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  -- 266: cvt.u32.u64 %r154, %rd38
  let r460 : BitVec 64 := (low32 y)
  -- 267: cvt.u32.u64 %r155, %rd37
  let r461 : BitVec 64 := (low32 (d.w 2283))
  -- 268: sub.s32 %r156, %r155, %r154
  let r462 : BitVec 64 := (sub32 r461 r460)
  -- 269: add.s32 %r157, %r156, 15
  let r463 : BitVec 64 := (addi r462 15)
  -- 270: shr.s32 %r158, %r157, 31
  let r464 : BitVec 64 := (shrs r463 31)
  -- 271: shr.u32 %r159, %r158, 28
  let r465 : BitVec 64 := (shru r464 28)
  -- 272: add.s32 %r160, %r157, %r159
  let r466 : BitVec 64 := (add32 r463 r465)
  -- 273: shr.s32 %r161, %r160, 4
  let r467 : BitVec 64 := (shrs r466 4)
  -- 274: add.s32 %r162, %r161, %r1793
  let r468 : BitVec 64 := (add32 r467 (d.w 2099))
  -- 275: add.s32 %r1792, %r1792, 2
  let r2098 : BitVec 64 := (addi (d.w 2098) 2)
  ⟨.load 19, setW [(461, r461), (468, r468), (2098, r2098)] d.w, d.p, d.x⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

/-- After `load_19` (276: `ld.global.b64 %rd1167, [%rd36+16]`). -/
@[expose]
def after_load_19 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  -- 277: cvt.u32.u64 %r163, %rd1167
  let r469 : BitVec 64 := (low32 y)
  -- 278: sub.s32 %r164, %r163, %r155
  let r470 : BitVec 64 := (sub32 r469 (d.w 461))
  -- 279: add.s32 %r165, %r164, 15
  let r471 : BitVec 64 := (addi r470 15)
  -- 280: shr.s32 %r166, %r165, 31
  let r472 : BitVec 64 := (shrs r471 31)
  -- 281: shr.u32 %r167, %r166, 28
  let r473 : BitVec 64 := (shru r472 28)
  -- 282: add.s32 %r168, %r165, %r167
  let r474 : BitVec 64 := (add32 r471 r473)
  -- 283: shr.s32 %r169, %r168, 4
  let r475 : BitVec 64 := (shrs r474 4)
  -- 284: add.s32 %r1793, %r169, %r162
  let r2099 : BitVec 64 := (add32 r475 (d.w 468))
  -- 285: and.b32 %r170, %r3, 1
  let r476 : BitVec 64 := (andi (d.w 309) 1)
  -- 286: setp.ne.b32 %p22, %r170, 0
  let p22 : Bool := (scmpi .ne .b r476 0)
  -- 287: not.pred %p23, %p22
  let p23 : Bool := (!p22)
  if p23 then
    -- 301: cvt.u32.u64 %r182, %rd2
    let r488 : BitVec 64 := (low32 (d.w 2248))
    -- 302: cvt.u32.u64 %r183, %rd3
    let r489 : BitVec 64 := (low32 (d.w 2249))
    -- 303: sub.s32 %r8, %r183, %r182
    let r314 : BitVec 64 := (sub32 r489 r488)
    -- 304: add.s32 %r184, %r8, 15
    let r490 : BitVec 64 := (addi r314 15)
    -- 305: shr.s32 %r185, %r184, 31
    let r491 : BitVec 64 := (shrs r490 31)
    -- 306: shr.u32 %r186, %r185, 28
    let r492 : BitVec 64 := (shru r491 28)
    -- 307: add.s32 %r187, %r184, %r186
    let r493 : BitVec 64 := (add32 r490 r492)
    -- 308: shr.s32 %r9, %r187, 4
    let r315 : BitVec 64 := (shrs r493 4)
    -- 309: mov.b32 %r181, -1
    let r487 : BitVec 64 := (i32 (-1))
    -- 310: mov.b32 %r179, 0
    let r485 : BitVec 64 := (i32 0)
    -- 311: mov.b32 %r180, %r179
    let r486 : BitVec 64 := r485
    ⟨.elect 4, setW [(2099, r2099), (314, r314), (315, r315), (487, r487), (486, r486)] d.w, d.p,
        d.x⟩
  else
    -- 289: mul.wide.u32 %rd41, %r1792, 8
    let r2287 : BitVec 64 := (mulWide .u (d.w 2098) 8)
    -- 290: add.s64 %rd42, %rd1, %rd41
    let r2288 : BitVec 64 := (add64 (d.w 2247) r2287)
    ⟨.load 20, setW [(3413, y), (2099, r2099), (2288, r2288)] d.w, d.p, d.x⟩

/-- After `load_20` (291: `ld.global.b64 %rd43, [%rd42+8]`). -/
@[expose]
def after_load_20 (L : Launch) (g : Nat) (d : D) (y : BitVec 64) : D :=
  -- 292: cvt.u32.u64 %r171, %rd43
  let r477 : BitVec 64 := (low32 y)
  -- 293: cvt.u32.u64 %r172, %rd1167
  let r478 : BitVec 64 := (low32 (d.w 3413))
  -- 294: sub.s32 %r173, %r171, %r172
  let r479 : BitVec 64 := (sub32 r477 r478)
  -- 295: add.s32 %r174, %r173, 15
  let r480 : BitVec 64 := (addi r479 15)
  -- 296: shr.s32 %r175, %r174, 31
  let r481 : BitVec 64 := (shrs r480 31)
  -- 297: shr.u32 %r176, %r175, 28
  let r482 : BitVec 64 := (shru r481 28)
  -- 298: add.s32 %r177, %r174, %r176
  let r483 : BitVec 64 := (add32 r480 r482)
  -- 299: shr.s32 %r178, %r177, 4
  let r484 : BitVec 64 := (shrs r483 4)
  -- 300: add.s32 %r1793, %r178, %r1793
  let r2099 : BitVec 64 := (add32 r484 (d.w 2099))
  -- 301: cvt.u32.u64 %r182, %rd2
  let r488 : BitVec 64 := (low32 (d.w 2248))
  -- 302: cvt.u32.u64 %r183, %rd3
  let r489 : BitVec 64 := (low32 (d.w 2249))
  -- 303: sub.s32 %r8, %r183, %r182
  let r314 : BitVec 64 := (sub32 r489 r488)
  -- 304: add.s32 %r184, %r8, 15
  let r490 : BitVec 64 := (addi r314 15)
  -- 305: shr.s32 %r185, %r184, 31
  let r491 : BitVec 64 := (shrs r490 31)
  -- 306: shr.u32 %r186, %r185, 28
  let r492 : BitVec 64 := (shru r491 28)
  -- 307: add.s32 %r187, %r184, %r186
  let r493 : BitVec 64 := (add32 r490 r492)
  -- 308: shr.s32 %r9, %r187, 4
  let r315 : BitVec 64 := (shrs r493 4)
  -- 309: mov.b32 %r181, -1
  let r487 : BitVec 64 := (i32 (-1))
  -- 310: mov.b32 %r179, 0
  let r485 : BitVec 64 := (i32 0)
  -- 311: mov.b32 %r180, %r179
  let r486 : BitVec 64 := r485
  ⟨.elect 4, setW [(2099, r2099), (314, r314), (315, r315), (487, r487), (486, r486)] d.w, d.p, d.x⟩

/-- The file after `elect_4` (312: `elect.sync %rx|%px, %r181`) elected lane `ld` and the two
moves
of its scope; `b` says whether this lane is the elected one. The site is unchanged:
the state describes the program counter three after the election. -/
@[expose]
def scope_elect_4 (d : D) (ld : Nat) (b : Bool) : D :=
  -- 313: mov.s32 %r180, 1
  let r486 : BitVec 64 := (sel b (i32 1) (d.w 486))
  -- 314: mov.s32 %r179, %rx
  let r485 : BitVec 64 := (BitVec.ofNat 64 ld)
  ⟨d.site, setW [(3423, (BitVec.ofNat 64 ld)), (486, r486), (485, r485)] d.w, setP [(3424, b)] d.p,
      d.x⟩

/-- After the scope of `elect_4`, from the file `scope_elect_4` gives. -/
@[expose]
def after_elect_4 (L : Launch) (g : Nat) (d : D) : D :=
  -- 315: setp.eq.b32 %p24, %r180, 0
  let p24 : Bool := (scmpi .eq .b (d.w 486) 0)
  -- 316: and.b32 %r188, %r1, 224
  let r494 : BitVec 64 := (andi (d.w 307) 224)
  -- 317: setp.ne.b32 %p25, %r188, 128
  let p25 : Bool := (scmpi .ne .b r494 128)
  -- 318: or.pred %p26, %p25, %p24
  let p26 : Bool := (p25 || p24)
  if p26 then
    ⟨.bar 2, d.w, d.p, d.x⟩
  else
    tail_320 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `mbarInit_10` (324: `mbarrier.init.shared::cta.b64 [%r190], %r189`). -/
@[expose]
def after_mbarInit_10 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.fenceMbarInit 2, d.w, d.p, d.x⟩

/-- After `fenceMbarInit_2` (325: `fence.mbarrier_init.release.cluster `). -/
@[expose]
def after_fenceMbarInit_2 (L : Launch) (g : Nat) (d : D) : D :=
  -- 326: mov.b32 %r191, 65536
  let r497 : BitVec 64 := (i32 65536)
  ⟨.mbarArrive 0, setW [(497, r497)] d.w, d.p, d.x⟩

/-- After `mbarArrive_0` (327: `mbarrier.arrive.expect_tx.shared::cta.b64 _, [%r1…`). -/
@[expose]
def after_mbarArrive_0 (L : Launch) (g : Nat) (d : D) : D :=
  -- 328: mad.lo.s32 %r194, %r1787, %r3, %r4
  let r500 : BitVec 64 := (mad32 (d.w 2093) (d.w 309) (d.w 310))
  -- 330: add.s32 %r192, %r225, 32768
  let r498 : BitVec 64 := (addi (d.w 531) 32768)
  -- 331: mov.b32 %r193, 0
  let r499 : BitVec 64 := (i32 0)
  -- 332: mov.b64 %rd44, 1152921504606846976
  let r2290 : BitVec 64 := (i64 1152921504606846976)
  ⟨.tensorCopy 0, setW [(500, r500), (498, r498), (499, r499), (2290, r2290)] d.w, d.p, d.x⟩

/-- After `tensorCopy_0` (333: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_0 (L : Launch) (g : Nat) (d : D) : D :=
  -- 334: add.s32 %r195, %r225, 36864
  let r501 : BitVec 64 := (addi (d.w 531) 36864)
  -- 335: mov.b32 %r196, 8
  let r502 : BitVec 64 := (i32 8)
  ⟨.tensorCopy 1, setW [(501, r501), (502, r502)] d.w, d.p, d.x⟩

/-- After `tensorCopy_1` (336: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_1 (L : Launch) (g : Nat) (d : D) : D :=
  -- 337: add.s32 %r197, %r225, 40960
  let r503 : BitVec 64 := (addi (d.w 531) 40960)
  -- 338: mov.b32 %r198, 16
  let r504 : BitVec 64 := (i32 16)
  ⟨.tensorCopy 2, setW [(503, r503), (504, r504)] d.w, d.p, d.x⟩

/-- After `tensorCopy_2` (339: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_2 (L : Launch) (g : Nat) (d : D) : D :=
  -- 340: add.s32 %r199, %r225, 45056
  let r505 : BitVec 64 := (addi (d.w 531) 45056)
  -- 341: mov.b32 %r200, 24
  let r506 : BitVec 64 := (i32 24)
  ⟨.tensorCopy 3, setW [(505, r505), (506, r506)] d.w, d.p, d.x⟩

/-- After `tensorCopy_3` (342: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_3 (L : Launch) (g : Nat) (d : D) : D :=
  -- 343: add.s32 %r201, %r225, 49152
  let r507 : BitVec 64 := (addi (d.w 531) 49152)
  -- 344: mov.b32 %r202, 32
  let r508 : BitVec 64 := (i32 32)
  ⟨.tensorCopy 4, setW [(507, r507), (508, r508)] d.w, d.p, d.x⟩

/-- After `tensorCopy_4` (345: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_4 (L : Launch) (g : Nat) (d : D) : D :=
  -- 346: add.s32 %r203, %r225, 53248
  let r509 : BitVec 64 := (addi (d.w 531) 53248)
  -- 347: mov.b32 %r204, 40
  let r510 : BitVec 64 := (i32 40)
  ⟨.tensorCopy 5, setW [(509, r509), (510, r510)] d.w, d.p, d.x⟩

/-- After `tensorCopy_5` (348: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_5 (L : Launch) (g : Nat) (d : D) : D :=
  -- 349: add.s32 %r205, %r225, 57344
  let r511 : BitVec 64 := (addi (d.w 531) 57344)
  -- 350: mov.b32 %r206, 48
  let r512 : BitVec 64 := (i32 48)
  ⟨.tensorCopy 6, setW [(511, r511), (512, r512)] d.w, d.p, d.x⟩

/-- After `tensorCopy_6` (351: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_6 (L : Launch) (g : Nat) (d : D) : D :=
  -- 352: add.s32 %r207, %r225, 61440
  let r513 : BitVec 64 := (addi (d.w 531) 61440)
  -- 353: mov.b32 %r208, 56
  let r514 : BitVec 64 := (i32 56)
  ⟨.tensorCopy 7, setW [(513, r513), (514, r514)] d.w, d.p, d.x⟩

/-- After `tensorCopy_7` (354: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_7 (L : Launch) (g : Nat) (d : D) : D :=
  -- 355: add.s32 %r209, %r225, 65536
  let r515 : BitVec 64 := (addi (d.w 531) 65536)
  -- 356: mov.b32 %r210, 64
  let r516 : BitVec 64 := (i32 64)
  ⟨.tensorCopy 8, setW [(515, r515), (516, r516)] d.w, d.p, d.x⟩

/-- After `tensorCopy_8` (357: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_8 (L : Launch) (g : Nat) (d : D) : D :=
  -- 358: add.s32 %r211, %r225, 69632
  let r517 : BitVec 64 := (addi (d.w 531) 69632)
  -- 359: mov.b32 %r212, 72
  let r518 : BitVec 64 := (i32 72)
  ⟨.tensorCopy 9, setW [(517, r517), (518, r518)] d.w, d.p, d.x⟩

/-- After `tensorCopy_9` (360: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_9 (L : Launch) (g : Nat) (d : D) : D :=
  -- 361: add.s32 %r213, %r225, 73728
  let r519 : BitVec 64 := (addi (d.w 531) 73728)
  -- 362: mov.b32 %r214, 80
  let r520 : BitVec 64 := (i32 80)
  ⟨.tensorCopy 10, setW [(519, r519), (520, r520)] d.w, d.p, d.x⟩

/-- After `tensorCopy_10` (363: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_10 (L : Launch) (g : Nat) (d : D) : D :=
  -- 364: add.s32 %r215, %r225, 77824
  let r521 : BitVec 64 := (addi (d.w 531) 77824)
  -- 365: mov.b32 %r216, 88
  let r522 : BitVec 64 := (i32 88)
  ⟨.tensorCopy 11, setW [(521, r521), (522, r522)] d.w, d.p, d.x⟩

/-- After `tensorCopy_11` (366: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_11 (L : Launch) (g : Nat) (d : D) : D :=
  -- 367: add.s32 %r217, %r225, 81920
  let r523 : BitVec 64 := (addi (d.w 531) 81920)
  -- 368: mov.b32 %r218, 96
  let r524 : BitVec 64 := (i32 96)
  ⟨.tensorCopy 12, setW [(523, r523), (524, r524)] d.w, d.p, d.x⟩

/-- After `tensorCopy_12` (369: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_12 (L : Launch) (g : Nat) (d : D) : D :=
  -- 370: add.s32 %r219, %r225, 86016
  let r525 : BitVec 64 := (addi (d.w 531) 86016)
  -- 371: mov.b32 %r220, 104
  let r526 : BitVec 64 := (i32 104)
  ⟨.tensorCopy 13, setW [(525, r525), (526, r526)] d.w, d.p, d.x⟩

/-- After `tensorCopy_13` (372: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_13 (L : Launch) (g : Nat) (d : D) : D :=
  -- 373: add.s32 %r221, %r225, 90112
  let r527 : BitVec 64 := (addi (d.w 531) 90112)
  -- 374: mov.b32 %r222, 112
  let r528 : BitVec 64 := (i32 112)
  ⟨.tensorCopy 14, setW [(527, r527), (528, r528)] d.w, d.p, d.x⟩

/-- After `tensorCopy_14` (375: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_14 (L : Launch) (g : Nat) (d : D) : D :=
  -- 376: add.s32 %r223, %r225, 94208
  let r529 : BitVec 64 := (addi (d.w 531) 94208)
  -- 377: mov.b32 %r224, 120
  let r530 : BitVec 64 := (i32 120)
  ⟨.tensorCopy 15, setW [(529, r529), (530, r530)] d.w, d.p, d.x⟩

/-- After `tensorCopy_15` (378: `cp.async.bulk.tensor.3d.shared::cluster.global.mb…`). -/
@[expose]
def after_tensorCopy_15 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.bar 2, d.w, d.p, d.x⟩

/-- After `bar_2` (379: `bar.sync 0`). -/
@[expose]
def after_bar_2 (L : Launch) (g : Nat) (d : D) : D :=
  -- 380: mov.b32 %r229, shared_mem
  let r535 : BitVec 64 := (sreg L.sharedBase)
  -- 381: add.s32 %r226, %r229, 98384
  let r532 : BitVec 64 := (addi r535 98384)
  -- 382: mov.b32 %r227, 0
  let r533 : BitVec 64 := (i32 0)
  -- 383: mov.b32 %r228, 10000000
  let r534 : BitVec 64 := (i32 10000000)
  ⟨.mbarWait 0, setW [(532, r532), (533, r533), (534, r534)] d.w, d.p, d.x⟩

/-- After `mbarWait_0` (384: `mbarrier.try_wait.parity.shared::cta.b64 P1, [%r2…`). -/
@[expose]
def after_mbarWait_0 (L : Launch) (g : Nat) (d : D) (ok : Bool) : D :=
  if ok then
    ⟨.fenceProxy 0, d.w, d.p, d.x⟩
  else
    ⟨.mbarWait 0, d.w, d.p, d.x⟩

/-- After `fenceProxy_0` (387: `fence.proxy.async.shared::cta `). -/
@[expose]
def after_fenceProxy_0 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  -- 388: and.b32 %r230, %r1, 31
  let r536 : BitVec 64 := (andi (d.w 307) 31)
  -- 389: shl.b32 %r231, %r1, 1
  let r537 : BitVec 64 := (shl (d.w 307) 1)
  -- 390: and.b32 %r232, %r231, 62
  let r538 : BitVec 64 := (andi r537 62)
  -- 391: or.b32 %r10, %r232, 1
  let r316 : BitVec 64 := (or32 r538 (i32 1))
  -- 392: shr.u32 %r11, %r230, 2
  let r317 : BitVec 64 := (shru r536 2)
  -- 393: and.b32 %r12, %r231, 6
  let r318 : BitVec 64 := (andi r537 6)
  -- 394: cvt.u16.u32 %rs2, %r2
  let r91 : BitVec 64 := (low16 (d.w 308))
  -- 395: sub.s16 %rs3, -7, %rs2
  let r92 : BitVec 64 := (isub16 (-7) r91)
  -- 396: and.b16 %rs4, %rs3, 255
  let r93 : BitVec 64 := (andi16 r92 255)
  -- 397: mul.lo.s16 %rs5, %rs4, 171
  let r94 : BitVec 64 := (muli16 r93 171)
  -- 398: shr.u16 %rs6, %rs5, 10
  let r95 : BitVec 64 := (shrui16 r94 10)
  -- 399: and.b16 %rs1, %rs6, 3
  let r90 : BitVec 64 := (andi16 r95 3)
  -- 400: setp.eq.b16 %p27, %rs1, 2
  let p27 : Bool := (scmpi16 .eq r90 2)
  -- 401: mov.b32 %r1795, %r2
  let r2101 : BitVec 64 := (d.w 308)
  if p27 then
    -- 453: shr.u32 %r266, %r1795, 1
    let r572 : BitVec 64 := (shru r2101 1)
    -- 454: shl.b32 %r267, %r1795, 3
    let r573 : BitVec 64 := (shl r2101 3)
    -- 455: and.b32 %r268, %r267, 120
    let r574 : BitVec 64 := (andi r573 120)
    -- 456: or.b32 %r269, %r268, %r12
    let r575 : BitVec 64 := (or32 r574 r318)
    -- 457: and.b32 %r270, %r266, 120
    let r576 : BitVec 64 := (andi r572 120)
    -- 458: or.b32 %r271, %r270, %r11
    let r577 : BitVec 64 := (or32 r576 r317)
    -- 459: shl.b32 %r272, %r271, 3
    let r578 : BitVec 64 := (shl r577 3)
    -- 460: shl.b32 %r273, %r269, 7
    let r579 : BitVec 64 := (shl r575 7)
    -- 461: and.b32 %r274, %r273, 15360
    let r580 : BitVec 64 := (andi r579 15360)
    -- 462: or.b32 %r275, %r274, %r12
    let r581 : BitVec 64 := (or32 r580 r318)
    -- 463: or.b32 %r276, %r275, %r272
    let r582 : BitVec 64 := (or32 r581 r578)
    -- 464: mul.wide.u32 %rd60, %r276, 4
    let r2306 : BitVec 64 := (mulWide .u r582 4)
    -- 465: mov.b32 %r277, shared_mem
    let r583 : BitVec 64 := (sreg L.sharedBase)
    -- 466: cvt.u64.u32 %rd61, %r277
    let r2307 : BitVec 64 := (zext r583)
    tail_467 L g ⟨d.site, setW [(316, r316), (317, r317), (318, r318), (2101, r2101), (579, r579),
          (582, r582), (2306, r2306), (583, r583), (2307, r2307)] d.w, d.p, d.x⟩
  else
    -- 403: cvt.u32.u16 %r13, %rs1
    let r319 : BitVec 64 := (zext16 r90)
    -- 404: mov.b32 %r1794, 0
    let r2100 : BitVec 64 := (i32 0)
    -- 405: mov.b32 %r1795, %r2
    let r2101 : BitVec 64 := (d.w 308)
    -- 406: shr.u32 %r235, %r1795, 1
    let r541 : BitVec 64 := (shru r2101 1)
    -- 407: shl.b32 %r236, %r1795, 3
    let r542 : BitVec 64 := (shl r2101 3)
    -- 408: and.b32 %r237, %r236, 120
    let r543 : BitVec 64 := (andi r542 120)
    -- 409: or.b32 %r238, %r237, %r12
    let r544 : BitVec 64 := (or32 r543 r318)
    -- 410: and.b32 %r239, %r235, 120
    let r545 : BitVec 64 := (andi r541 120)
    -- 411: or.b32 %r240, %r239, %r11
    let r546 : BitVec 64 := (or32 r545 r317)
    -- 412: shl.b32 %r241, %r240, 3
    let r547 : BitVec 64 := (shl r546 3)
    -- 413: shl.b32 %r242, %r238, 7
    let r548 : BitVec 64 := (shl r544 7)
    -- 414: and.b32 %r243, %r242, 15360
    let r549 : BitVec 64 := (andi r548 15360)
    -- 415: or.b32 %r244, %r243, %r12
    let r550 : BitVec 64 := (or32 r549 r318)
    -- 416: or.b32 %r245, %r244, %r241
    let r551 : BitVec 64 := (or32 r550 r547)
    -- 417: mul.wide.u32 %rd46, %r245, 4
    let r2292 : BitVec 64 := (mulWide .u r551 4)
    -- 418: mov.b32 %r246, shared_mem
    let r552 : BitVec 64 := (sreg L.sharedBase)
    -- 419: cvt.u64.u32 %rd47, %r246
    let r2293 : BitVec 64 := (zext r552)
    tail_420 L g ⟨d.site, setW [(316, r316), (317, r317), (318, r318), (319, r319), (2100, r2100),
          (2101, r2101), (548, r548), (551, r551), (2292, r2292), (552, r552), (2293, r2293)] d.w,
        d.p, d.x⟩

/-- After `load_21` (426: `ld.b32 %r233, [%rd53]`). -/
@[expose]
def after_load_21 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  -- 428: shl.b32 %r247, %r245, 1
  let r553 : BitVec 64 := (shl (d.w 551) 1)
  -- 429: add.s32 %r248, %r246, %r247
  let r554 : BitVec 64 := (add32 (d.w 552) r553)
  ⟨.store 0, setW [(554, r554)] d.w, d.p, valueEx (valueEx d.x [(539, v)])
      (Run.r427_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(539, v)]⟩))⟩

/-- After `store_0` (430: `st.shared.b16 [%r248], %rs7`). -/
@[expose]
def after_store_0 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  -- 431: shl.b32 %r249, %r1795, 2
  let r555 : BitVec 64 := (shl (d.w 2101) 2)
  -- 432: and.b32 %r250, %r249, 960
  let r556 : BitVec 64 := (andi r555 960)
  -- 433: add.s32 %r251, %r242, 128
  let r557 : BitVec 64 := (addi (d.w 548) 128)
  -- 434: and.b32 %r252, %r251, 15360
  let r558 : BitVec 64 := (andi r557 15360)
  -- 435: or.b32 %r253, %r10, %r250
  let r559 : BitVec 64 := (or32 (d.w 316) r556)
  -- 436: or.b32 %r254, %r253, %r252
  let r560 : BitVec 64 := (or32 r559 r558)
  -- 437: mul.wide.u32 %rd54, %r254, 4
  let r2300 : BitVec 64 := (mulWide .u r560 4)
  tail_438 L g ⟨d.site, setW [(560, r560), (2300, r2300)] d.w, d.p, d.x⟩

/-- After `load_22` (443: `ld.b32 %r234, [%rd59]`). -/
@[expose]
def after_load_22 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  -- 445: shl.b32 %r255, %r254, 1
  let r561 : BitVec 64 := (shl (d.w 560) 1)
  -- 446: add.s32 %r256, %r246, %r255
  let r562 : BitVec 64 := (add32 (d.w 552) r561)
  ⟨.store 1, setW [(562, r562)] d.w, d.p, valueEx (valueEx d.x [(540, v)])
      (Run.r444_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(540, v)]⟩))⟩

/-- After `store_1` (447: `st.shared.b16 [%r256], %rs8`). -/
@[expose]
def after_store_1 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  -- 448: add.s32 %r1795, %r1795, 6
  let r2101 : BitVec 64 := (addi (d.w 2101) 6)
  -- 449: add.s32 %r1794, %r1794, 1
  let r2100 : BitVec 64 := (addi (d.w 2100) 1)
  -- 450: xor.b32 %r257, %r1794, %r13
  let r563 : BitVec 64 := (xor32 r2100 (d.w 319))
  -- 451: setp.ne.b32 %p28, %r257, 2
  let p28 : Bool := (scmpi .ne .b r563 2)
  if p28 then
    -- 406: shr.u32 %r235, %r1795, 1
    let r541 : BitVec 64 := (shru r2101 1)
    -- 407: shl.b32 %r236, %r1795, 3
    let r542 : BitVec 64 := (shl r2101 3)
    -- 408: and.b32 %r237, %r236, 120
    let r543 : BitVec 64 := (andi r542 120)
    -- 409: or.b32 %r238, %r237, %r12
    let r544 : BitVec 64 := (or32 r543 (d.w 318))
    -- 410: and.b32 %r239, %r235, 120
    let r545 : BitVec 64 := (andi r541 120)
    -- 411: or.b32 %r240, %r239, %r11
    let r546 : BitVec 64 := (or32 r545 (d.w 317))
    -- 412: shl.b32 %r241, %r240, 3
    let r547 : BitVec 64 := (shl r546 3)
    -- 413: shl.b32 %r242, %r238, 7
    let r548 : BitVec 64 := (shl r544 7)
    -- 414: and.b32 %r243, %r242, 15360
    let r549 : BitVec 64 := (andi r548 15360)
    -- 415: or.b32 %r244, %r243, %r12
    let r550 : BitVec 64 := (or32 r549 (d.w 318))
    -- 416: or.b32 %r245, %r244, %r241
    let r551 : BitVec 64 := (or32 r550 r547)
    -- 417: mul.wide.u32 %rd46, %r245, 4
    let r2292 : BitVec 64 := (mulWide .u r551 4)
    -- 418: mov.b32 %r246, shared_mem
    let r552 : BitVec 64 := (sreg L.sharedBase)
    -- 419: cvt.u64.u32 %rd47, %r246
    let r2293 : BitVec 64 := (zext r552)
    tail_420 L g ⟨d.site, setW [(2101, r2101), (2100, r2100), (548, r548), (551, r551), (2292,
            r2292), (552, r552), (2293, r2293)] d.w, d.p, d.x⟩
  else
    -- 453: shr.u32 %r266, %r1795, 1
    let r572 : BitVec 64 := (shru r2101 1)
    -- 454: shl.b32 %r267, %r1795, 3
    let r573 : BitVec 64 := (shl r2101 3)
    -- 455: and.b32 %r268, %r267, 120
    let r574 : BitVec 64 := (andi r573 120)
    -- 456: or.b32 %r269, %r268, %r12
    let r575 : BitVec 64 := (or32 r574 (d.w 318))
    -- 457: and.b32 %r270, %r266, 120
    let r576 : BitVec 64 := (andi r572 120)
    -- 458: or.b32 %r271, %r270, %r11
    let r577 : BitVec 64 := (or32 r576 (d.w 317))
    -- 459: shl.b32 %r272, %r271, 3
    let r578 : BitVec 64 := (shl r577 3)
    -- 460: shl.b32 %r273, %r269, 7
    let r579 : BitVec 64 := (shl r575 7)
    -- 461: and.b32 %r274, %r273, 15360
    let r580 : BitVec 64 := (andi r579 15360)
    -- 462: or.b32 %r275, %r274, %r12
    let r581 : BitVec 64 := (or32 r580 (d.w 318))
    -- 463: or.b32 %r276, %r275, %r272
    let r582 : BitVec 64 := (or32 r581 r578)
    -- 464: mul.wide.u32 %rd60, %r276, 4
    let r2306 : BitVec 64 := (mulWide .u r582 4)
    -- 465: mov.b32 %r277, shared_mem
    let r583 : BitVec 64 := (sreg L.sharedBase)
    -- 466: cvt.u64.u32 %rd61, %r277
    let r2307 : BitVec 64 := (zext r583)
    tail_467 L g ⟨d.site, setW [(2101, r2101), (579, r579), (582, r582), (2306, r2306), (583, r583),
          (2307, r2307)] d.w, d.p, d.x⟩

/-- After `load_23` (473: `ld.b32 %r258, [%rd67]`). -/
@[expose]
def after_load_23 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  -- 475: shl.b32 %r278, %r276, 1
  let r584 : BitVec 64 := (shl (d.w 582) 1)
  -- 476: add.s32 %r279, %r277, %r278
  let r585 : BitVec 64 := (add32 (d.w 583) r584)
  ⟨.store 2, setW [(585, r585)] d.w, d.p, valueEx (valueEx d.x [(564, v)])
      (Run.r474_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(564, v)]⟩))⟩

/-- After `store_2` (477: `st.shared.b16 [%r279], %rs9`). -/
@[expose]
def after_store_2 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  -- 478: shl.b32 %r280, %r1795, 2
  let r586 : BitVec 64 := (shl (d.w 2101) 2)
  -- 479: and.b32 %r281, %r280, 960
  let r587 : BitVec 64 := (andi r586 960)
  -- 480: add.s32 %r282, %r273, 128
  let r588 : BitVec 64 := (addi (d.w 579) 128)
  -- 481: and.b32 %r283, %r282, 15360
  let r589 : BitVec 64 := (andi r588 15360)
  -- 482: or.b32 %r284, %r10, %r281
  let r590 : BitVec 64 := (or32 (d.w 316) r587)
  -- 483: or.b32 %r285, %r284, %r283
  let r591 : BitVec 64 := (or32 r590 r589)
  -- 484: mul.wide.u32 %rd68, %r285, 4
  let r2314 : BitVec 64 := (mulWide .u r591 4)
  tail_485 L g ⟨d.site, setW [(591, r591), (2314, r2314)] d.w, d.p, d.x⟩

/-- After `load_24` (490: `ld.b32 %r259, [%rd73]`). -/
@[expose]
def after_load_24 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  -- 492: shl.b32 %r286, %r285, 1
  let r592 : BitVec 64 := (shl (d.w 591) 1)
  -- 493: add.s32 %r287, %r277, %r286
  let r593 : BitVec 64 := (add32 (d.w 583) r592)
  ⟨.store 3, setW [(593, r593)] d.w, d.p, valueEx (valueEx d.x [(565, v)])
      (Run.r491_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(565, v)]⟩))⟩

/-- After `store_3` (494: `st.shared.b16 [%r287], %rs10`). -/
@[expose]
def after_store_3 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  -- 495: add.s32 %r288, %r1795, 6
  let r594 : BitVec 64 := (addi (d.w 2101) 6)
  -- 496: shr.u32 %r289, %r288, 1
  let r595 : BitVec 64 := (shru r594 1)
  -- 497: shl.b32 %r290, %r288, 3
  let r596 : BitVec 64 := (shl r594 3)
  -- 498: and.b32 %r291, %r290, 120
  let r597 : BitVec 64 := (andi r596 120)
  -- 499: or.b32 %r292, %r291, %r12
  let r598 : BitVec 64 := (or32 r597 (d.w 318))
  -- 500: and.b32 %r293, %r289, 120
  let r599 : BitVec 64 := (andi r595 120)
  -- 501: or.b32 %r294, %r293, %r11
  let r600 : BitVec 64 := (or32 r599 (d.w 317))
  -- 502: shl.b32 %r295, %r294, 3
  let r601 : BitVec 64 := (shl r600 3)
  -- 503: shl.b32 %r296, %r292, 7
  let r602 : BitVec 64 := (shl r598 7)
  -- 504: and.b32 %r297, %r296, 15360
  let r603 : BitVec 64 := (andi r602 15360)
  -- 505: or.b32 %r298, %r297, %r12
  let r604 : BitVec 64 := (or32 r603 (d.w 318))
  -- 506: or.b32 %r299, %r298, %r295
  let r605 : BitVec 64 := (or32 r604 r601)
  -- 507: mul.wide.u32 %rd74, %r299, 4
  let r2320 : BitVec 64 := (mulWide .u r605 4)
  tail_508 L g ⟨d.site, setW [(594, r594), (602, r602), (605, r605), (2320, r2320)] d.w, d.p, d.x⟩

/-- After `load_25` (513: `ld.b32 %r260, [%rd79]`). -/
@[expose]
def after_load_25 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  -- 515: shl.b32 %r300, %r299, 1
  let r606 : BitVec 64 := (shl (d.w 605) 1)
  -- 516: add.s32 %r301, %r277, %r300
  let r607 : BitVec 64 := (add32 (d.w 583) r606)
  ⟨.store 4, setW [(607, r607)] d.w, d.p, valueEx (valueEx d.x [(566, v)])
      (Run.r514_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(566, v)]⟩))⟩

/-- After `store_4` (517: `st.shared.b16 [%r301], %rs11`). -/
@[expose]
def after_store_4 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  -- 518: shl.b32 %r302, %r288, 2
  let r608 : BitVec 64 := (shl (d.w 594) 2)
  -- 519: and.b32 %r303, %r302, 960
  let r609 : BitVec 64 := (andi r608 960)
  -- 520: add.s32 %r304, %r296, 128
  let r610 : BitVec 64 := (addi (d.w 602) 128)
  -- 521: and.b32 %r305, %r304, 15360
  let r611 : BitVec 64 := (andi r610 15360)
  -- 522: or.b32 %r306, %r10, %r303
  let r612 : BitVec 64 := (or32 (d.w 316) r609)
  -- 523: or.b32 %r307, %r306, %r305
  let r613 : BitVec 64 := (or32 r612 r611)
  -- 524: mul.wide.u32 %rd80, %r307, 4
  let r2326 : BitVec 64 := (mulWide .u r613 4)
  tail_525 L g ⟨d.site, setW [(613, r613), (2326, r2326)] d.w, d.p, d.x⟩

/-- After `load_26` (530: `ld.b32 %r261, [%rd85]`). -/
@[expose]
def after_load_26 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  -- 532: shl.b32 %r308, %r307, 1
  let r614 : BitVec 64 := (shl (d.w 613) 1)
  -- 533: add.s32 %r309, %r277, %r308
  let r615 : BitVec 64 := (add32 (d.w 583) r614)
  ⟨.store 5, setW [(615, r615)] d.w, d.p, valueEx (valueEx d.x [(567, v)])
      (Run.r531_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(567, v)]⟩))⟩

/-- After `store_5` (534: `st.shared.b16 [%r309], %rs12`). -/
@[expose]
def after_store_5 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  -- 535: add.s32 %r310, %r1795, 12
  let r616 : BitVec 64 := (addi (d.w 2101) 12)
  -- 536: shr.u32 %r311, %r310, 1
  let r617 : BitVec 64 := (shru r616 1)
  -- 537: shl.b32 %r312, %r310, 3
  let r618 : BitVec 64 := (shl r616 3)
  -- 538: and.b32 %r313, %r312, 120
  let r619 : BitVec 64 := (andi r618 120)
  -- 539: or.b32 %r314, %r313, %r12
  let r620 : BitVec 64 := (or32 r619 (d.w 318))
  -- 540: and.b32 %r315, %r311, 120
  let r621 : BitVec 64 := (andi r617 120)
  -- 541: or.b32 %r316, %r315, %r11
  let r622 : BitVec 64 := (or32 r621 (d.w 317))
  -- 542: shl.b32 %r317, %r316, 3
  let r623 : BitVec 64 := (shl r622 3)
  -- 543: shl.b32 %r318, %r314, 7
  let r624 : BitVec 64 := (shl r620 7)
  -- 544: and.b32 %r319, %r318, 15360
  let r625 : BitVec 64 := (andi r624 15360)
  -- 545: or.b32 %r320, %r319, %r12
  let r626 : BitVec 64 := (or32 r625 (d.w 318))
  -- 546: or.b32 %r321, %r320, %r317
  let r627 : BitVec 64 := (or32 r626 r623)
  -- 547: mul.wide.u32 %rd86, %r321, 4
  let r2332 : BitVec 64 := (mulWide .u r627 4)
  tail_548 L g ⟨d.site, setW [(616, r616), (624, r624), (627, r627), (2332, r2332)] d.w, d.p, d.x⟩

/-- After `load_27` (553: `ld.b32 %r262, [%rd91]`). -/
@[expose]
def after_load_27 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  -- 555: shl.b32 %r322, %r321, 1
  let r628 : BitVec 64 := (shl (d.w 627) 1)
  -- 556: add.s32 %r323, %r277, %r322
  let r629 : BitVec 64 := (add32 (d.w 583) r628)
  ⟨.store 6, setW [(629, r629)] d.w, d.p, valueEx (valueEx d.x [(568, v)])
      (Run.r554_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(568, v)]⟩))⟩

/-- After `store_6` (557: `st.shared.b16 [%r323], %rs13`). -/
@[expose]
def after_store_6 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  -- 558: shl.b32 %r324, %r310, 2
  let r630 : BitVec 64 := (shl (d.w 616) 2)
  -- 559: and.b32 %r325, %r324, 960
  let r631 : BitVec 64 := (andi r630 960)
  -- 560: add.s32 %r326, %r318, 128
  let r632 : BitVec 64 := (addi (d.w 624) 128)
  -- 561: and.b32 %r327, %r326, 15360
  let r633 : BitVec 64 := (andi r632 15360)
  -- 562: or.b32 %r328, %r10, %r325
  let r634 : BitVec 64 := (or32 (d.w 316) r631)
  -- 563: or.b32 %r329, %r328, %r327
  let r635 : BitVec 64 := (or32 r634 r633)
  -- 564: mul.wide.u32 %rd92, %r329, 4
  let r2338 : BitVec 64 := (mulWide .u r635 4)
  tail_565 L g ⟨d.site, setW [(635, r635), (2338, r2338)] d.w, d.p, d.x⟩

/-- After `load_28` (570: `ld.b32 %r263, [%rd97]`). -/
@[expose]
def after_load_28 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  -- 572: shl.b32 %r330, %r329, 1
  let r636 : BitVec 64 := (shl (d.w 635) 1)
  -- 573: add.s32 %r331, %r277, %r330
  let r637 : BitVec 64 := (add32 (d.w 583) r636)
  ⟨.store 7, setW [(637, r637)] d.w, d.p, valueEx (valueEx d.x [(569, v)])
      (Run.r571_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(569, v)]⟩))⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

/-- After `store_7` (574: `st.shared.b16 [%r331], %rs14`). -/
@[expose]
def after_store_7 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  -- 575: add.s32 %r332, %r1795, 18
  let r638 : BitVec 64 := (addi (d.w 2101) 18)
  -- 576: shr.u32 %r333, %r332, 1
  let r639 : BitVec 64 := (shru r638 1)
  -- 577: shl.b32 %r334, %r332, 3
  let r640 : BitVec 64 := (shl r638 3)
  -- 578: and.b32 %r335, %r334, 120
  let r641 : BitVec 64 := (andi r640 120)
  -- 579: or.b32 %r336, %r335, %r12
  let r642 : BitVec 64 := (or32 r641 (d.w 318))
  -- 580: and.b32 %r337, %r333, 120
  let r643 : BitVec 64 := (andi r639 120)
  -- 581: or.b32 %r338, %r337, %r11
  let r644 : BitVec 64 := (or32 r643 (d.w 317))
  -- 582: shl.b32 %r339, %r338, 3
  let r645 : BitVec 64 := (shl r644 3)
  -- 583: shl.b32 %r340, %r336, 7
  let r646 : BitVec 64 := (shl r642 7)
  -- 584: and.b32 %r341, %r340, 15360
  let r647 : BitVec 64 := (andi r646 15360)
  -- 585: or.b32 %r342, %r341, %r12
  let r648 : BitVec 64 := (or32 r647 (d.w 318))
  -- 586: or.b32 %r343, %r342, %r339
  let r649 : BitVec 64 := (or32 r648 r645)
  -- 587: mul.wide.u32 %rd98, %r343, 4
  let r2344 : BitVec 64 := (mulWide .u r649 4)
  tail_588 L g ⟨d.site, setW [(638, r638), (646, r646), (649, r649), (2344, r2344)] d.w, d.p, d.x⟩

/-- After `load_29` (593: `ld.b32 %r264, [%rd103]`). -/
@[expose]
def after_load_29 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  -- 595: shl.b32 %r344, %r343, 1
  let r650 : BitVec 64 := (shl (d.w 649) 1)
  -- 596: add.s32 %r345, %r277, %r344
  let r651 : BitVec 64 := (add32 (d.w 583) r650)
  ⟨.store 8, setW [(651, r651)] d.w, d.p, valueEx (valueEx d.x [(570, v)])
      (Run.r594_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(570, v)]⟩))⟩

/-- After `store_8` (597: `st.shared.b16 [%r345], %rs15`). -/
@[expose]
def after_store_8 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  -- 598: shl.b32 %r346, %r332, 2
  let r652 : BitVec 64 := (shl (d.w 638) 2)
  -- 599: and.b32 %r347, %r346, 960
  let r653 : BitVec 64 := (andi r652 960)
  -- 600: add.s32 %r348, %r340, 128
  let r654 : BitVec 64 := (addi (d.w 646) 128)
  -- 601: and.b32 %r349, %r348, 15360
  let r655 : BitVec 64 := (andi r654 15360)
  -- 602: or.b32 %r350, %r10, %r347
  let r656 : BitVec 64 := (or32 (d.w 316) r653)
  -- 603: or.b32 %r351, %r350, %r349
  let r657 : BitVec 64 := (or32 r656 r655)
  -- 604: mul.wide.u32 %rd104, %r351, 4
  let r2350 : BitVec 64 := (mulWide .u r657 4)
  tail_605 L g ⟨d.site, setW [(657, r657), (2350, r2350)] d.w, d.p, d.x⟩

/-- After `load_30` (610: `ld.b32 %r265, [%rd109]`). -/
@[expose]
def after_load_30 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  -- 612: shl.b32 %r352, %r351, 1
  let r658 : BitVec 64 := (shl (d.w 657) 1)
  -- 613: add.s32 %r353, %r277, %r352
  let r659 : BitVec 64 := (add32 (d.w 583) r658)
  ⟨.store 9, setW [(659, r659)] d.w, d.p, valueEx (valueEx d.x [(571, v)])
      (Run.r611_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(571, v)]⟩))⟩

/-- After `store_9` (614: `st.shared.b16 [%r353], %rs16`). -/
@[expose]
def after_store_9 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  -- 615: add.s32 %r14, %r1795, 24
  let r320 : BitVec 64 := (addi (d.w 2101) 24)
  -- 616: setp.lt.u32 %p29, %r1795, 232
  let p29 : Bool := (scmpi .lt .u (d.w 2101) 232)
  -- 617: mov.b32 %r1795, %r14
  let r2101 : BitVec 64 := r320
  if p29 then
    -- 453: shr.u32 %r266, %r1795, 1
    let r572 : BitVec 64 := (shru r2101 1)
    -- 454: shl.b32 %r267, %r1795, 3
    let r573 : BitVec 64 := (shl r2101 3)
    -- 455: and.b32 %r268, %r267, 120
    let r574 : BitVec 64 := (andi r573 120)
    -- 456: or.b32 %r269, %r268, %r12
    let r575 : BitVec 64 := (or32 r574 (d.w 318))
    -- 457: and.b32 %r270, %r266, 120
    let r576 : BitVec 64 := (andi r572 120)
    -- 458: or.b32 %r271, %r270, %r11
    let r577 : BitVec 64 := (or32 r576 (d.w 317))
    -- 459: shl.b32 %r272, %r271, 3
    let r578 : BitVec 64 := (shl r577 3)
    -- 460: shl.b32 %r273, %r269, 7
    let r579 : BitVec 64 := (shl r575 7)
    -- 461: and.b32 %r274, %r273, 15360
    let r580 : BitVec 64 := (andi r579 15360)
    -- 462: or.b32 %r275, %r274, %r12
    let r581 : BitVec 64 := (or32 r580 (d.w 318))
    -- 463: or.b32 %r276, %r275, %r272
    let r582 : BitVec 64 := (or32 r581 r578)
    -- 464: mul.wide.u32 %rd60, %r276, 4
    let r2306 : BitVec 64 := (mulWide .u r582 4)
    -- 465: mov.b32 %r277, shared_mem
    let r583 : BitVec 64 := (sreg L.sharedBase)
    -- 466: cvt.u64.u32 %rd61, %r277
    let r2307 : BitVec 64 := (zext r583)
    tail_467 L g ⟨d.site, setW [(2101, r2101), (579, r579), (582, r582), (2306, r2306), (583, r583),
          (2307, r2307)] d.w, d.p, d.x⟩
  else
    -- 619: setp.gt.u32 %p30, %r1, 127
    let p30 : Bool := (scmpi .gt .u (d.w 307) 127)
    some (some ⟨.bar 3, d.w, setP [(30, p30)] d.p, d.x⟩)

/-- After `bar_3` (620: `bar.sync 0`). -/
@[expose]
def after_bar_3 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.bar 4, d.w, d.p, d.x⟩

/-- After `bar_4` (621: `bar.sync 0`). -/
@[expose]
def after_bar_4 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  -- 622: shl.b32 %r354, %r1, 4
  let r660 : BitVec 64 := (shl (d.w 307) 4)
  -- 623: and.b32 %r355, %r354, 48
  let r661 : BitVec 64 := (andi r660 48)
  -- 624: shl.b32 %r356, %r2, 8
  let r662 : BitVec 64 := (shl (d.w 308) 8)
  -- 625: or.b32 %r357, %r355, %r11
  let r663 : BitVec 64 := (or32 r661 (d.w 317))
  -- 626: or.b32 %r358, %r357, %r356
  let r664 : BitVec 64 := (or32 r663 r662)
  -- 627: mul.wide.u32 %rd110, %r358, 4
  let r2356 : BitVec 64 := (mulWide .u r664 4)
  -- 628: mov.b32 %r359, shared_mem
  let r665 : BitVec 64 := (sreg L.sharedBase)
  -- 629: cvt.u64.u32 %rd111, %r359
  let r2357 : BitVec 64 := (zext r665)
  tail_630 L g ⟨d.site, setW [(2356, r2356), (2357, r2357)] d.w, d.p, d.x⟩

/-- After `load_31` (765: `ld.b32 %r1907, [%rd116]`). -/
@[expose]
def after_load_31 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 32, d.w, d.p, valueEx (valueEx d.x [(2213, v)])
      (Run.r766_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2213, v)]⟩))⟩

/-- After `load_32` (770: `ld.b32 %r1906, [%rd120]`). -/
@[expose]
def after_load_32 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 33, d.w, d.p, valueEx (valueEx d.x [(2212, v)])
      (Run.r771_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2212, v)]⟩))⟩

/-- After `load_33` (775: `ld.b32 %r1905, [%rd124]`). -/
@[expose]
def after_load_33 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 34, d.w, d.p, valueEx (valueEx d.x [(2211, v)])
      (Run.r776_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2211, v)]⟩))⟩

/-- After `load_34` (780: `ld.b32 %r1904, [%rd128]`). -/
@[expose]
def after_load_34 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 35, d.w, d.p, valueEx (valueEx d.x [(2210, v)])
      (Run.r781_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2210, v)]⟩))⟩

/-- After `load_35` (785: `ld.b32 %r1903, [%rd132]`). -/
@[expose]
def after_load_35 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 36, d.w, d.p, valueEx (valueEx d.x [(2209, v)])
      (Run.r786_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2209, v)]⟩))⟩

/-- After `load_36` (790: `ld.b32 %r1902, [%rd136]`). -/
@[expose]
def after_load_36 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 37, d.w, d.p, valueEx (valueEx d.x [(2208, v)])
      (Run.r791_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2208, v)]⟩))⟩

/-- After `load_37` (795: `ld.b32 %r1901, [%rd140]`). -/
@[expose]
def after_load_37 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 38, d.w, d.p, valueEx (valueEx d.x [(2207, v)])
      (Run.r796_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2207, v)]⟩))⟩

/-- After `load_38` (800: `ld.b32 %r1900, [%rd144]`). -/
@[expose]
def after_load_38 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 39, d.w, d.p, valueEx (valueEx d.x [(2206, v)])
      (Run.r801_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2206, v)]⟩))⟩

/-- After `load_39` (805: `ld.b32 %r1899, [%rd148]`). -/
@[expose]
def after_load_39 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 40, d.w, d.p, valueEx (valueEx d.x [(2205, v)])
      (Run.r806_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2205, v)]⟩))⟩

/-- After `load_40` (810: `ld.b32 %r1898, [%rd152]`). -/
@[expose]
def after_load_40 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 41, d.w, d.p, valueEx (valueEx d.x [(2204, v)])
      (Run.r811_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2204, v)]⟩))⟩

/-- After `load_41` (815: `ld.b32 %r1897, [%rd156]`). -/
@[expose]
def after_load_41 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 42, d.w, d.p, valueEx (valueEx d.x [(2203, v)])
      (Run.r816_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2203, v)]⟩))⟩

/-- After `load_42` (820: `ld.b32 %r1896, [%rd160]`). -/
@[expose]
def after_load_42 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 43, d.w, d.p, valueEx (valueEx d.x [(2202, v)])
      (Run.r821_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2202, v)]⟩))⟩

/-- After `load_43` (825: `ld.b32 %r1895, [%rd164]`). -/
@[expose]
def after_load_43 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 44, d.w, d.p, valueEx (valueEx d.x [(2201, v)])
      (Run.r826_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2201, v)]⟩))⟩

/-- After `load_44` (830: `ld.b32 %r1894, [%rd168]`). -/
@[expose]
def after_load_44 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 45, d.w, d.p, valueEx (valueEx d.x [(2200, v)])
      (Run.r831_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2200, v)]⟩))⟩

/-- After `load_45` (835: `ld.b32 %r1893, [%rd172]`). -/
@[expose]
def after_load_45 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 46, d.w, d.p, valueEx (valueEx d.x [(2199, v)])
      (Run.r836_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2199, v)]⟩))⟩

/-- After `load_46` (840: `ld.b32 %r1892, [%rd176]`). -/
@[expose]
def after_load_46 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 47, d.w, d.p, valueEx (valueEx d.x [(2198, v)])
      (Run.r841_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2198, v)]⟩))⟩

/-- After `load_47` (845: `ld.b32 %r1891, [%rd180]`). -/
@[expose]
def after_load_47 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 48, d.w, d.p, valueEx (valueEx d.x [(2197, v)])
      (Run.r846_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2197, v)]⟩))⟩

/-- After `load_48` (850: `ld.b32 %r1890, [%rd184]`). -/
@[expose]
def after_load_48 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 49, d.w, d.p, valueEx (valueEx d.x [(2196, v)])
      (Run.r851_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2196, v)]⟩))⟩

/-- After `load_49` (855: `ld.b32 %r1889, [%rd188]`). -/
@[expose]
def after_load_49 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 50, d.w, d.p, valueEx (valueEx d.x [(2195, v)])
      (Run.r856_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2195, v)]⟩))⟩

/-- After `load_50` (860: `ld.b32 %r1888, [%rd192]`). -/
@[expose]
def after_load_50 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 51, d.w, d.p, valueEx (valueEx d.x [(2194, v)])
      (Run.r861_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2194, v)]⟩))⟩

/-- After `load_51` (865: `ld.b32 %r1887, [%rd196]`). -/
@[expose]
def after_load_51 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 52, d.w, d.p, valueEx (valueEx d.x [(2193, v)])
      (Run.r866_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2193, v)]⟩))⟩

/-- After `load_52` (870: `ld.b32 %r1886, [%rd200]`). -/
@[expose]
def after_load_52 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 53, d.w, d.p, valueEx (valueEx d.x [(2192, v)])
      (Run.r871_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2192, v)]⟩))⟩

/-- After `load_53` (875: `ld.b32 %r1885, [%rd204]`). -/
@[expose]
def after_load_53 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 54, d.w, d.p, valueEx (valueEx d.x [(2191, v)])
      (Run.r876_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2191, v)]⟩))⟩

/-- After `load_54` (880: `ld.b32 %r1884, [%rd208]`). -/
@[expose]
def after_load_54 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 55, d.w, d.p, valueEx (valueEx d.x [(2190, v)])
      (Run.r881_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2190, v)]⟩))⟩

/-- After `load_55` (885: `ld.b32 %r1883, [%rd212]`). -/
@[expose]
def after_load_55 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 56, d.w, d.p, valueEx (valueEx d.x [(2189, v)])
      (Run.r886_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2189, v)]⟩))⟩

/-- After `load_56` (890: `ld.b32 %r1882, [%rd216]`). -/
@[expose]
def after_load_56 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 57, d.w, d.p, valueEx (valueEx d.x [(2188, v)])
      (Run.r891_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2188, v)]⟩))⟩

/-- After `load_57` (895: `ld.b32 %r1881, [%rd220]`). -/
@[expose]
def after_load_57 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 58, d.w, d.p, valueEx (valueEx d.x [(2187, v)])
      (Run.r896_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2187, v)]⟩))⟩

/-- After `load_58` (900: `ld.b32 %r1880, [%rd224]`). -/
@[expose]
def after_load_58 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 59, d.w, d.p, valueEx (valueEx d.x [(2186, v)])
      (Run.r901_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2186, v)]⟩))⟩

/-- After `load_59` (905: `ld.b32 %r1879, [%rd228]`). -/
@[expose]
def after_load_59 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 60, d.w, d.p, valueEx (valueEx d.x [(2185, v)])
      (Run.r906_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2185, v)]⟩))⟩

/-- After `load_60` (910: `ld.b32 %r1878, [%rd232]`). -/
@[expose]
def after_load_60 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 61, d.w, d.p, valueEx (valueEx d.x [(2184, v)])
      (Run.r911_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2184, v)]⟩))⟩

/-- After `load_61` (915: `ld.b32 %r1877, [%rd236]`). -/
@[expose]
def after_load_61 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 62, d.w, d.p, valueEx (valueEx d.x [(2183, v)])
      (Run.r916_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2183, v)]⟩))⟩

/-- After `load_62` (920: `ld.b32 %r1876, [%rd240]`). -/
@[expose]
def after_load_62 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 63, d.w, d.p, valueEx (valueEx d.x [(2182, v)])
      (Run.r921_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2182, v)]⟩))⟩

/-- After `load_63` (925: `ld.b32 %r1875, [%rd244]`). -/
@[expose]
def after_load_63 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 64, d.w, d.p, valueEx (valueEx d.x [(2181, v)])
      (Run.r926_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2181, v)]⟩))⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

end

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.StartupTransitions

/-! # Store register transitions -/

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

/-- After `warpMma_95` (2768: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_95 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2769: add.s32 %r1546, %r1706, 48256
  let r1852 : BitVec 64 := (addi (d.w 2012) 48256)
  ⟨.matrixLoad 42, setW [(1852, r1852)] d.w, d.p, valueEx d.x ([1848, 1849, 1850, 1851].zip vs)⟩

/-- After `matrixLoadMx_42` (2770: `ldmatrix.sync.aligned.x4.trans.m8n8.shared.b16 {%…`). -/
@[expose]
def after_matrixLoadMx_42 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.load 173, d.w, d.p, valueEx d.x ([1866, 1867, 1868, 1869].zip vs)⟩

/-- After `load_173` (2771: `ld.shared.b32 %r1721, [%r1708+49664]`). -/
@[expose]
def after_load_173 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 174, d.w, d.p, valueEx d.x [(2027, v)]⟩

/-- After `load_174` (2772: `ld.shared.b32 %r1722, [%r1708+49696]`). -/
@[expose]
def after_load_174 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.matrixStore 12, d.w, d.p, valueEx (valueEx d.x [(2028, v)])
      (Run.r2773_facts2 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2028, v)]⟩))⟩

/-- After `matrixStoreWr_12` (2793: `stmatrix.sync.aligned.x4.trans.m8n8.shared.b16 [%…`). -/
@[expose]
def after_matrixStoreWr_12 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.matrixStore 13, d.w, d.p, valueEx (d.x) (Run.r2794_facts2 (valueOf ⟨d.site, d.w, d.p, d.x⟩))⟩

/-- After `matrixStoreWr_13` (2814: `stmatrix.sync.aligned.x4.trans.m8n8.shared.b16 [%…`). -/
@[expose]
def after_matrixStoreWr_13 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.warpMma 96, d.w, d.p, d.x⟩

/-- After `warpMma_96` (2815: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_96 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 97, d.w, d.p, valueEx d.x ([1862, 1863, 1864, 1865].zip vs)⟩

/-- After `warpMma_97` (2816: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_97 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 98, d.w, d.p, valueEx d.x ([1870, 1871, 1872, 1873].zip vs)⟩

/-- After `warpMma_98` (2817: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_98 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 99, d.w, d.p, valueEx d.x ([1874, 1875, 1876, 1877].zip vs)⟩

/-- After `warpMma_99` (2818: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_99 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2819: add.s32 %r1576, %r1706, 48768
  let r1882 : BitVec 64 := (addi (d.w 2012) 48768)
  ⟨.matrixLoad 43, setW [(1882, r1882)] d.w, d.p, valueEx d.x ([1878, 1879, 1880, 1881].zip vs)⟩

/-- After `matrixLoadMx_43` (2820: `ldmatrix.sync.aligned.x4.trans.m8n8.shared.b16 {%…`). -/
@[expose]
def after_matrixLoadMx_43 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.load 175, d.w, d.p, valueEx d.x ([1896, 1897, 1898, 1899].zip vs)⟩

/-- After `load_175` (2821: `ld.shared.b32 %r1723, [%r1708+49728]`). -/
@[expose]
def after_load_175 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 176, d.w, d.p, valueEx d.x [(2029, v)]⟩

/-- After `load_176` (2822: `ld.shared.b32 %r1724, [%r1708+49760]`). -/
@[expose]
def after_load_176 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.matrixStore 14, d.w, d.p, valueEx (valueEx d.x [(2030, v)])
      (Run.r2823_facts2 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2030, v)]⟩))⟩

/-- After `matrixStoreWr_14` (2843: `stmatrix.sync.aligned.x4.trans.m8n8.shared.b16 [%…`). -/
@[expose]
def after_matrixStoreWr_14 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.matrixStore 15, d.w, d.p, valueEx (d.x) (Run.r2844_facts2 (valueOf ⟨d.site, d.w, d.p, d.x⟩))⟩

/-- After `matrixStoreWr_15` (2864: `stmatrix.sync.aligned.x4.trans.m8n8.shared.b16 [%…`). -/
@[expose]
def after_matrixStoreWr_15 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.warpMma 100, d.w, d.p, d.x⟩

/-- After `warpMma_100` (2865: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_100 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 101, d.w, d.p, valueEx d.x ([1892, 1893, 1894, 1895].zip vs)⟩

/-- After `warpMma_101` (2866: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_101 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 102, d.w, d.p, valueEx d.x ([1900, 1901, 1902, 1903].zip vs)⟩

/-- After `warpMma_102` (2867: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_102 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 103, d.w, d.p, valueEx d.x ([1904, 1905, 1906, 1907].zip vs)⟩

/-- After `warpMma_103` (2868: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_103 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixStore 16, d.w, d.p, valueEx (valueEx d.x ([1908, 1909, 1910, 1911].zip vs)) (
        Run.r2869_facts2
        (valueOf ⟨d.site, d.w, d.p, valueEx d.x ([1908, 1909, 1910, 1911].zip vs)⟩))⟩

/-- After `matrixStoreWr_16` (2889: `stmatrix.sync.aligned.x4.trans.m8n8.shared.b16 [%…`). -/
@[expose]
def after_matrixStoreWr_16 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.matrixStore 17, d.w, d.p, valueEx (d.x) (Run.r2890_facts2 (valueOf ⟨d.site, d.w, d.p, d.x⟩))⟩

/-- After `matrixStoreWr_17` (2910: `stmatrix.sync.aligned.x4.trans.m8n8.shared.b16 [%…`). -/
@[expose]
def after_matrixStoreWr_17 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2911: mov.b32 %r1615, 8
  let r1921 : BitVec 64 := (i32 8)
  -- 2912: mov.b32 %r1616, 128
  let r1922 : BitVec 64 := (i32 128)
  ⟨.bar 6, setW [(1921, r1921), (1922, r1922)] d.w, d.p, d.x⟩

/-- After `bar_6` (2913: `bar.sync %r1615, %r1616`). -/
@[expose]
def after_bar_6 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.fenceProxy 2, d.w, d.p, d.x⟩

/-- After `fenceProxy_2` (2914: `fence.proxy.async.shared::cta `). -/
@[expose]
def after_fenceProxy_2 (L : Launch) (g : Nat) (d : D) : D :=
  if (d.p 72) then
    -- 2917: mov.b32 %r1726, shared_mem
    let r2032 : BitVec 64 := (sreg L.sharedBase)
    -- 2918: add.s32 %r1727, %r1726, %r1699
    let r2033 : BitVec 64 := (add32 r2032 (d.w 2005))
    -- 2919: add.s32 %r1725, %r1727, 98352
    let r2031 : BitVec 64 := (addi r2033 98352)
    ⟨.mbarArrive 4, setW [(2031, r2031)] d.w, d.p, d.x⟩
  else
    ⟨.trap 9, d.w, d.p, d.x⟩

/-- After `mbarArrive_4` (2920: `mbarrier.arrive.shared::cta.b64 _, [%r1725]`). -/
@[expose]
def after_mbarArrive_4 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  if (d.p 71) then
    -- 2923: mov.b32 %r1730, shared_mem
    let r2036 : BitVec 64 := (sreg L.sharedBase)
    -- 2924: add.s32 %r1731, %r1730, %r1633
    let r2037 : BitVec 64 := (add32 r2036 (d.w 1939))
    -- 2925: add.s32 %r1728, %r1731, 98328
    let r2034 : BitVec 64 := (addi r2037 98328)
    -- 2926: mov.b32 %r1729, 0
    let r2035 : BitVec 64 := (i32 0)
    tail_2927 L g ⟨d.site, setW [(2034, r2034), (2035, r2035)] d.w, d.p, d.x⟩
  else
    some (some ⟨.trap 10, d.w, d.p, d.x⟩)

/-- After `mbarArrive_5` (2928: `mbarrier.arrive.shared::cluster.b64 _, [remAddr32]`). -/
@[expose]
def after_mbarArrive_5 (L : Launch) (g : Nat) (d : D) : D :=
  if (d.p 73) then
    -- 2931: add.s32 %r1732, %r1802, 1
    let r2038 : BitVec 64 := (addi (d.w 2108) 1)
    -- 2932: setp.eq.b32 %p74, %r1732, 3
    let p74 : Bool := (scmpi .eq .b r2038 3)
    -- 2933: selp.b32 %r1802, 0, %r1732, %p74
    let r2108 : BitVec 64 := (sel p74 (i32 0) r2038)
    -- 2934: selp.b32 %r1733, 1, 0, %p74
    let r2039 : BitVec 64 := (sel p74 (i32 1) (i32 0))
    -- 2935: xor.b32 %r1801, %r1801, %r1733
    let r2107 : BitVec 64 := (xor32 (d.w 2107) r2039)
    -- 2936: add.s32 %r1734, %r1804, 1
    let r2040 : BitVec 64 := (addi (d.w 2110) 1)
    -- 2937: setp.eq.b32 %p75, %r1734, 2
    let p75 : Bool := (scmpi .eq .b r2040 2)
    -- 2938: selp.b32 %r1804, 0, %r1734, %p75
    let r2110 : BitVec 64 := (sel p75 (i32 0) r2040)
    -- 2939: selp.b32 %r1735, 1, 0, %p75
    let r2041 : BitVec 64 := (sel p75 (i32 1) (i32 0))
    -- 2940: xor.b32 %r1803, %r1803, %r1735
    let r2109 : BitVec 64 := (xor32 (d.w 2109) r2041)
    -- 2941: add.s32 %r1800, %r1800, 1
    let r2106 : BitVec 64 := (addi (d.w 2106) 1)
    -- 2942: setp.eq.b32 %p76, %r1800, 0
    let p76 : Bool := (scmpi .eq .b r2106 0)
    if p76 then
      -- 3111: mov.u32 %r1736, %tid.x
      let r2042 : BitVec 64 := (sreg ((L.tidOf g).get .x))
      -- 3112: setp.gt.u32 %p77, %r1736, 127
      let p77 : Bool := (scmpi .gt .u r2042 127)
      ⟨.bar 7, setW [(2042, r2042)] d.w, setP [(77, p77)] d.p, d.x⟩
    else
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
        ⟨.mbarWait 7, setW [(2108, r2108), (2107, r2107), (2110, r2110), (2109, r2109), (2106,
                r2106), (1151, r1151), (1152, r1152)] d.w, d.p, d.x⟩
      else
        ⟨.trap 7, d.w, d.p, d.x⟩
  else
    ⟨.trap 11, d.w, d.p, d.x⟩

/-- After `mbarWait_9` (2987: `mbarrier.try_wait.parity.shared::cta.b64 P1, [%r7…`). -/
@[expose]
def after_mbarWait_9 (L : Launch) (g : Nat) (d : D) (ok : Bool) : D :=
  if ok then
    -- 2990: shl.b32 %r773, %r1806, 4
    let r1079 : BitVec 64 := (shl (d.w 2112) 4)
    -- 2991: sub.s32 %r774, %r8, %r773
    let r1080 : BitVec 64 := (sub32 (d.w 314) r1079)
    -- 2992: setp.gt.s32 %p59, %r774, 15
    let p59 : Bool := (scmpi .gt .s r1080 15)
    if p59 then
      -- 3044: mov.b32 %r809, shared_mem
      let r1115 : BitVec 64 := (sreg L.sharedBase)
      -- 3045: add.s32 %r810, %r809, %r770
      let r1116 : BitVec 64 := (add32 r1115 (d.w 1076))
      -- 3046: mad.lo.s32 %r811, %r1808, 4088, %r810
      let r1117 : BitVec 64 := (mad32 (d.w 2114) (i32 4088) r1116)
      -- 3047: cvt.u32.u64 %r812, %rd2
      let r1118 : BitVec 64 := (low32 (d.w 2248))
      -- 3048: add.s32 %r777, %r773, %r812
      let r1083 : BitVec 64 := (add32 r1079 r1118)
      -- 3049: add.s32 %r775, %r811, 86912
      let r1081 : BitVec 64 := (addi r1117 86912)
      -- 3050: mov.u32 %r780, %ctaid.y
      let r1086 : BitVec 64 := (sreg ((L.ctaidOf (g / L.block)).get .y))
      -- 3051: mov.b32 %r776, 0
      let r1082 : BitVec 64 := (i32 0)
      ⟨.tensorCopy 226, setW [(1117, r1117), (1083, r1083), (1081, r1081), (1086, r1086), (1082,
              r1082)] d.w, d.p, d.x⟩
    else
      -- 2994: setp.lt.s32 %p60, %r774, 1
      let p60 : Bool := (scmpi .lt .s r1080 1)
      if p60 then
        -- 3084: mov.u32 %r826, %tid.x
        let r1132 : BitVec 64 := (sreg ((L.tidOf g).get .x))
        -- 3085: setp.lt.u32 %p63, %r826, 128
        let p63 : Bool := (scmpi .lt .u r1132 128)
        -- 3086: setp.lt.u32 %p64, %r826, 160
        let p64 : Bool := (scmpi .lt .u r1132 160)
        -- 3087: selp.b32 %r827, 1, 2, %p64
        let r1133 : BitVec 64 := (sel p64 (i32 1) (i32 2))
        -- 3088: selp.b32 %r828, 0, %r827, %p63
        let r1134 : BitVec 64 := (sel p63 (i32 0) r1133)
        -- 3089: setp.eq.b32 %p65, %r828, 2
        let p65 : Bool := (scmpi .eq .b r1134 2)
        -- 3090: selp.b32 %r829, 2, 0, %p65
        let r1135 : BitVec 64 := (sel p65 (i32 2) (i32 0))
        -- 3091: selp.b32 %r830, 1, %r829, %p63
        let r1136 : BitVec 64 := (sel p63 (i32 1) r1135)
        -- 3092: setp.gt.u32 %p66, %r830, 1
        let p66 : Bool := (scmpi .gt .u r1136 1)
        ⟨.bulkWait 0, d.w, setP [(66, p66)] d.p, d.x⟩
      else
        -- 2996: mov.b32 %r1809, 0
        let r2115 : BitVec 64 := (i32 0)
        tail_2997 L g ⟨d.site, setW [(2115, r2115)] d.w, d.p, d.x⟩
  else
    ⟨.mbarWait 9, d.w, d.p, d.x⟩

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

/-- After `loadEl3_0` (3020: `ld.shared.v4.b32 {%r820,%r821,%r822,%r823}, [%r18…`). -/
@[expose]
def after_loadEl3_0 (L : Launch) (g : Nat) (d : D) (v0 v1 v2 v : Value) : D :=
  ⟨.store 10, d.w, d.p, valueEx (valueEx d.x ([1126, 1127, 1128, 1129].zip [v0, v1, v2, v])) (
        Run.r3021_facts4
        (valueOf ⟨d.site, d.w, d.p, valueEx d.x ([1126, 1127, 1128, 1129].zip [v0, v1, v2, v])⟩))⟩

/-- After `store_10` (3025: `st.global.b16 [%rd1168+-8], %rs23`). -/
@[expose]
def after_store_10 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.store 11, d.w, d.p, d.x⟩

/-- After `store_11` (3026: `st.global.b16 [%rd1168+-6], %rs24`). -/
@[expose]
def after_store_11 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.store 12, d.w, d.p, d.x⟩

/-- After `store_12` (3027: `st.global.b16 [%rd1168+-4], %rs21`). -/
@[expose]
def after_store_12 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.store 13, d.w, d.p, d.x⟩

/-- After `store_13` (3028: `st.global.b16 [%rd1168+-2], %rs22`). -/
@[expose]
def after_store_13 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.store 14, d.w, d.p, d.x⟩

/-- After `store_14` (3029: `st.global.b16 [%rd1168], %rs19`). -/
@[expose]
def after_store_14 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.store 15, d.w, d.p, d.x⟩

/-- After `store_15` (3030: `st.global.b16 [%rd1168+2], %rs20`). -/
@[expose]
def after_store_15 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.store 16, d.w, d.p, d.x⟩

/-- After `store_16` (3031: `st.global.b16 [%rd1168+4], %rs17`). -/
@[expose]
def after_store_16 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.store 17, d.w, d.p, d.x⟩

/-- After `store_17` (3032: `st.global.b16 [%rd1168+6], %rs18`). -/
@[expose]
def after_store_17 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3033: add.s32 %r1811, %r1811, 8
  let r2117 : BitVec 64 := (addi (d.w 2117) 8)
  -- 3034: add.s32 %r1810, %r1810, 256
  let r2116 : BitVec 64 := (addi (d.w 2116) 256)
  -- 3035: add.s64 %rd1168, %rd1168, 16
  let r3414 : BitVec 64 := (addi64 (d.w 3414) 16)
  -- 3036: setp.ne.b32 %p61, %r1811, 128
  let p61 : Bool := (scmpi .ne .b r2117 128)
  if p61 then
    ⟨.load 177, setW [(2117, r2117), (2116, r2116), (3414, r3414)] d.w, d.p, d.x⟩
  else
    -- 3038: add.s32 %r1809, %r1809, 1
    let r2115 : BitVec 64 := (addi (d.w 2115) 1)
    -- 3039: max.s32 %r824, %r1805, 1
    let r1130 : BitVec 64 := (max32 (d.w 2111) (i32 1))
    -- 3040: min.s32 %r825, %r824, 16
    let r1131 : BitVec 64 := (min32 r1130 (i32 16))
    -- 3041: setp.eq.b32 %p62, %r1809, %r825
    let p62 : Bool := (scmp .eq .b r2115 r1131)
    if p62 then
      -- 3084: mov.u32 %r826, %tid.x
      let r1132 : BitVec 64 := (sreg ((L.tidOf g).get .x))
      -- 3085: setp.lt.u32 %p63, %r826, 128
      let p63 : Bool := (scmpi .lt .u r1132 128)
      -- 3086: setp.lt.u32 %p64, %r826, 160
      let p64 : Bool := (scmpi .lt .u r1132 160)
      -- 3087: selp.b32 %r827, 1, 2, %p64
      let r1133 : BitVec 64 := (sel p64 (i32 1) (i32 2))
      -- 3088: selp.b32 %r828, 0, %r827, %p63
      let r1134 : BitVec 64 := (sel p63 (i32 0) r1133)
      -- 3089: setp.eq.b32 %p65, %r828, 2
      let p65 : Bool := (scmpi .eq .b r1134 2)
      -- 3090: selp.b32 %r829, 2, 0, %p65
      let r1135 : BitVec 64 := (sel p65 (i32 2) (i32 0))
      -- 3091: selp.b32 %r830, 1, %r829, %p63
      let r1136 : BitVec 64 := (sel p63 (i32 1) r1135)
      -- 3092: setp.gt.u32 %p66, %r830, 1
      let p66 : Bool := (scmpi .gt .u r1136 1)
      ⟨.bulkWait 0, d.w, setP [(66, p66)] d.p, d.x⟩
    else
      tail_2997 L g ⟨d.site, setW [(2115, r2115)] d.w, d.p, d.x⟩

/-- After `tensorCopy_226` (3052: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_226 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3053: add.s32 %r778, %r811, 87168
  let r1084 : BitVec 64 := (addi (d.w 1117) 87168)
  ⟨.tensorCopy 227, setW [(1084, r1084)] d.w, d.p, d.x⟩

/-- After `tensorCopy_227` (3054: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_227 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3055: add.s32 %r781, %r811, 87424
  let r1087 : BitVec 64 := (addi (d.w 1117) 87424)
  ⟨.tensorCopy 228, setW [(1087, r1087)] d.w, d.p, d.x⟩

/-- After `tensorCopy_228` (3056: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_228 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3057: add.s32 %r783, %r811, 87680
  let r1089 : BitVec 64 := (addi (d.w 1117) 87680)
  ⟨.tensorCopy 229, setW [(1089, r1089)] d.w, d.p, d.x⟩

/-- After `tensorCopy_229` (3058: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_229 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3059: add.s32 %r785, %r811, 87936
  let r1091 : BitVec 64 := (addi (d.w 1117) 87936)
  ⟨.tensorCopy 230, setW [(1091, r1091)] d.w, d.p, d.x⟩

/-- After `tensorCopy_230` (3060: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_230 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3061: add.s32 %r787, %r811, 88192
  let r1093 : BitVec 64 := (addi (d.w 1117) 88192)
  ⟨.tensorCopy 231, setW [(1093, r1093)] d.w, d.p, d.x⟩

/-- After `tensorCopy_231` (3062: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_231 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3063: add.s32 %r789, %r811, 88448
  let r1095 : BitVec 64 := (addi (d.w 1117) 88448)
  ⟨.tensorCopy 232, setW [(1095, r1095)] d.w, d.p, d.x⟩

/-- After `tensorCopy_232` (3064: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_232 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3065: add.s32 %r791, %r811, 88704
  let r1097 : BitVec 64 := (addi (d.w 1117) 88704)
  ⟨.tensorCopy 233, setW [(1097, r1097)] d.w, d.p, d.x⟩

/-- After `tensorCopy_233` (3066: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_233 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3067: add.s32 %r793, %r811, 88960
  let r1099 : BitVec 64 := (addi (d.w 1117) 88960)
  ⟨.tensorCopy 234, setW [(1099, r1099)] d.w, d.p, d.x⟩

/-- After `tensorCopy_234` (3068: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_234 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3069: add.s32 %r795, %r811, 89216
  let r1101 : BitVec 64 := (addi (d.w 1117) 89216)
  ⟨.tensorCopy 235, setW [(1101, r1101)] d.w, d.p, d.x⟩

/-- After `tensorCopy_235` (3070: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_235 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3071: add.s32 %r797, %r811, 89472
  let r1103 : BitVec 64 := (addi (d.w 1117) 89472)
  ⟨.tensorCopy 236, setW [(1103, r1103)] d.w, d.p, d.x⟩

/-- After `tensorCopy_236` (3072: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_236 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3073: add.s32 %r799, %r811, 89728
  let r1105 : BitVec 64 := (addi (d.w 1117) 89728)
  ⟨.tensorCopy 237, setW [(1105, r1105)] d.w, d.p, d.x⟩

/-- After `tensorCopy_237` (3074: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_237 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3075: add.s32 %r801, %r811, 89984
  let r1107 : BitVec 64 := (addi (d.w 1117) 89984)
  ⟨.tensorCopy 238, setW [(1107, r1107)] d.w, d.p, d.x⟩

/-- After `tensorCopy_238` (3076: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_238 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3077: add.s32 %r803, %r811, 90240
  let r1109 : BitVec 64 := (addi (d.w 1117) 90240)
  ⟨.tensorCopy 239, setW [(1109, r1109)] d.w, d.p, d.x⟩

/-- After `tensorCopy_239` (3078: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_239 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3079: add.s32 %r805, %r811, 90496
  let r1111 : BitVec 64 := (addi (d.w 1117) 90496)
  ⟨.tensorCopy 240, setW [(1111, r1111)] d.w, d.p, d.x⟩

/-- After `tensorCopy_240` (3080: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_240 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3081: add.s32 %r807, %r811, 90752
  let r1113 : BitVec 64 := (addi (d.w 1117) 90752)
  ⟨.tensorCopy 241, setW [(1113, r1113)] d.w, d.p, d.x⟩

/-- After `tensorCopy_241` (3082: `cp.async.bulk.tensor.3d.global.shared::cta.bulk_g…`). -/
@[expose]
def after_tensorCopy_241 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.bulkCommit 0, d.w, d.p, d.x⟩

/-- After `bulkCommit_0` (3083: `cp.async.bulk.commit_group `). -/
@[expose]
def after_bulkCommit_0 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3084: mov.u32 %r826, %tid.x
  let r1132 : BitVec 64 := (sreg ((L.tidOf g).get .x))
  -- 3085: setp.lt.u32 %p63, %r826, 128
  let p63 : Bool := (scmpi .lt .u r1132 128)
  -- 3086: setp.lt.u32 %p64, %r826, 160
  let p64 : Bool := (scmpi .lt .u r1132 160)
  -- 3087: selp.b32 %r827, 1, 2, %p64
  let r1133 : BitVec 64 := (sel p64 (i32 1) (i32 2))
  -- 3088: selp.b32 %r828, 0, %r827, %p63
  let r1134 : BitVec 64 := (sel p63 (i32 0) r1133)
  -- 3089: setp.eq.b32 %p65, %r828, 2
  let p65 : Bool := (scmpi .eq .b r1134 2)
  -- 3090: selp.b32 %r829, 2, 0, %p65
  let r1135 : BitVec 64 := (sel p65 (i32 2) (i32 0))
  -- 3091: selp.b32 %r830, 1, %r829, %p63
  let r1136 : BitVec 64 := (sel p63 (i32 1) r1135)
  -- 3092: setp.gt.u32 %p66, %r830, 1
  let p66 : Bool := (scmpi .gt .u r1136 1)
  ⟨.bulkWait 0, d.w, setP [(66, p66)] d.p, d.x⟩

/-- After `bulkWait_0` (3093: `cp.async.bulk.wait_group.read 0`). -/
@[expose]
def after_bulkWait_0 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  if (d.p 66) then
    -- 3096: shl.b32 %r832, %r1808, 3
    let r1138 : BitVec 64 := (shl (d.w 2114) 3)
    -- 3097: mov.b32 %r833, shared_mem
    let r1139 : BitVec 64 := (sreg L.sharedBase)
    -- 3098: add.s32 %r834, %r833, %r832
    let r1140 : BitVec 64 := (add32 r1139 r1138)
    -- 3099: add.s32 %r831, %r834, 98368
    let r1137 : BitVec 64 := (addi r1140 98368)
    tail_3100 L g ⟨d.site, setW [(1137, r1137)] d.w, d.p, d.x⟩
  else
    some (some ⟨.trap 13, d.w, d.p, d.x⟩)

/-- After `mbarArrive_6` (3101: `mbarrier.arrive.shared::cluster.b64 _, [remAddr32]`). -/
@[expose]
def after_mbarArrive_6 (L : Launch) (g : Nat) (d : D) : D :=
  -- 3102: add.s32 %r835, %r1808, 1
  let r1141 : BitVec 64 := (addi (d.w 2114) 1)
  -- 3103: setp.eq.b32 %p67, %r835, 2
  let p67 : Bool := (scmpi .eq .b r1141 2)
  -- 3104: selp.b32 %r1808, 0, %r835, %p67
  let r2114 : BitVec 64 := (sel p67 (i32 0) r1141)
  -- 3105: selp.b32 %r836, 1, 0, %p67
  let r1142 : BitVec 64 := (sel p67 (i32 1) (i32 0))
  -- 3106: xor.b32 %r1807, %r1807, %r836
  let r2113 : BitVec 64 := (xor32 (d.w 2113) r1142)
  -- 3107: add.s32 %r1806, %r1806, 1
  let r2112 : BitVec 64 := (addi (d.w 2112) 1)
  -- 3108: add.s32 %r1805, %r1805, -16
  let r2111 : BitVec 64 := (addi (d.w 2111) (-16))
  -- 3109: setp.ne.b32 %p68, %r1806, %r20
  let p68 : Bool := (scmp .ne .b r2112 (d.w 326))
  if p68 then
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
      ⟨.mbarWait 9, setW [(2114, r2114), (2113, r2113), (2112, r2112), (2111, r2111), (1076, r1076),
            (1074, r1074), (1075, r1075)] d.w, d.p, d.x⟩
    else
      ⟨.trap 12, d.w, d.p, d.x⟩
  else
    -- 3111: mov.u32 %r1736, %tid.x
    let r2042 : BitVec 64 := (sreg ((L.tidOf g).get .x))
    -- 3112: setp.gt.u32 %p77, %r1736, 127
    let p77 : Bool := (scmpi .gt .u r2042 127)
    ⟨.bar 7, setW [(2042, r2042)] d.w, setP [(77, p77)] d.p, d.x⟩

/-- After `bar_7` (3113: `bar.sync 0`). -/
@[expose]
def after_bar_7 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  if (d.p 77) then
    -- 3768: setp.eq.b32 %p78, %r180, 0
    let p78 : Bool := (scmpi .eq .b (d.w 486) 0)
    -- 3769: setp.lt.u32 %p79, %r1736, 128
    let p79 : Bool := (scmpi .lt .u (d.w 2042) 128)
    -- 3770: setp.lt.u32 %p80, %r1736, 160
    let p80 : Bool := (scmpi .lt .u (d.w 2042) 160)
    -- 3771: selp.b32 %r1746, 1, 2, %p80
    let r2052 : BitVec 64 := (sel p80 (i32 1) (i32 2))
    -- 3772: selp.b32 %r1747, 0, %r1746, %p79
    let r2053 : BitVec 64 := (sel p79 (i32 0) r2052)
    -- 3773: setp.ne.b32 %p81, %r1747, 2
    let p81 : Bool := (scmpi .ne .b r2053 2)
    some (some ⟨.fenceProxy 3, d.w, setP [(78, p78), (81, p81)] d.p, d.x⟩)
  else
    -- 3115: shl.b32 %r1737, %r1736, 4
    let r2043 : BitVec 64 := (shl (d.w 2042) 4)
    -- 3116: and.b32 %r1738, %r1737, 48
    let r2044 : BitVec 64 := (andi r2043 48)
    -- 3117: and.b32 %r1739, %r1736, 31
    let r2045 : BitVec 64 := (andi (d.w 2042) 31)
    -- 3118: shr.u32 %r1740, %r1739, 2
    let r2046 : BitVec 64 := (shru r2045 2)
    -- 3119: or.b32 %r1741, %r1738, %r1740
    let r2047 : BitVec 64 := (or32 r2044 r2046)
    -- 3120: shl.b32 %r1742, %r1736, 3
    let r2048 : BitVec 64 := (shl (d.w 2042) 3)
    -- 3121: and.b32 %r1743, %r1742, 7936
    let r2049 : BitVec 64 := (andi r2048 7936)
    -- 3122: or.b32 %r1744, %r1741, %r1743
    let r2050 : BitVec 64 := (or32 r2047 r2049)
    -- 3123: mul.wide.u32 %rd648, %r1744, 4
    let r2894 : BitVec 64 := (mulWide .u r2050 4)
    -- 3124: mov.b32 %r1745, shared_mem
    let r2051 : BitVec 64 := (sreg L.sharedBase)
    -- 3125: cvt.u64.u32 %rd649, %r1745
    let r2895 : BitVec 64 := (zext r2051)
    tail_3126 L g ⟨d.site, setW [(2894, r2894), (2895, r2895)] d.w, d.p, d.x⟩

/-- After `store_18` (3132: `st.b32 [%rd655], %r1907`). -/
@[expose]
def after_store_18 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3133 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_19` (3137: `st.b32 [%rd659], %r1906`). -/
@[expose]
def after_store_19 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3138 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_20` (3142: `st.b32 [%rd663], %r1905`). -/
@[expose]
def after_store_20 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3143 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_21` (3147: `st.b32 [%rd667], %r1904`). -/
@[expose]
def after_store_21 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3148 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_22` (3152: `st.b32 [%rd671], %r1903`). -/
@[expose]
def after_store_22 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3153 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_23` (3157: `st.b32 [%rd675], %r1902`). -/
@[expose]
def after_store_23 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3158 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_24` (3162: `st.b32 [%rd679], %r1901`). -/
@[expose]
def after_store_24 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3163 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_25` (3167: `st.b32 [%rd683], %r1900`). -/
@[expose]
def after_store_25 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3168 L g ⟨d.site, d.w, d.p, d.x⟩

/-- After `store_26` (3172: `st.b32 [%rd687], %r1899`). -/
@[expose]
def after_store_26 (L : Launch) (g : Nat) (d : D) : Option (Option D) :=
  tail_3173 L g ⟨d.site, d.w, d.p, d.x⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

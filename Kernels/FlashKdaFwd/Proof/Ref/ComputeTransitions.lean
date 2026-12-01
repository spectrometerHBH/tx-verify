-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.FlashKdaFwd.Proof.Ref.StartupTransitions

/-! # Compute register transitions -/

section

public section

namespace PTX.Kernels.FlashKdaFwd.Proof.Thread
open PTX PTX.Proof PTX.Flow PTX.Flow.Arith32

noncomputable section

-- A generated transition names the launch, the thread and its lets whether it reads them or not.
set_option linter.unusedVariables false

/-- After `mbarWait_4` (2081: `mbarrier.try_wait.parity.shared::cta.b64 P1, [%r7…`). -/
@[expose]
def after_mbarWait_4 (L : Launch) (g : Nat) (d : D) (ok : Bool) : D :=
  if ok then
    -- 2084: add.s32 %r750, %r1799, 1
    let r1056 : BitVec 64 := (addi (d.w 2105) 1)
    -- 2085: setp.eq.b32 %p46, %r750, 3
    let p46 : Bool := (scmpi .eq .b r1056 3)
    -- 2086: selp.b32 %r751, 0, %r750, %p46
    let r1057 : BitVec 64 := (sel p46 (i32 0) r1056)
    -- 2087: selp.b32 %r752, 1, 0, %p46
    let r1058 : BitVec 64 := (sel p46 (i32 1) (i32 0))
    -- 2088: xor.b32 %r744, %r1798, %r752
    let r1050 : BitVec 64 := (xor32 (d.w 2104) r1058)
    -- 2089: shl.b32 %r753, %r751, 3
    let r1059 : BitVec 64 := (shl r1057 3)
    -- 2090: add.s32 %r754, %r748, %r753
    let r1060 : BitVec 64 := (add32 (d.w 1054) r1059)
    -- 2091: add.s32 %r743, %r754, 98328
    let r1049 : BitVec 64 := (addi r1060 98328)
    ⟨.mbarWait 5, setW [(1057, r1057), (1050, r1050), (1049, r1049)] d.w, d.p, d.x⟩
  else
    ⟨.mbarWait 4, d.w, d.p, d.x⟩

/-- After `mbarWait_5` (2092: `mbarrier.try_wait.parity.shared::cta.b64 P1, [%r7…`). -/
@[expose]
def after_mbarWait_5 (L : Launch) (g : Nat) (d : D) (ok : Bool) : D :=
  if ok then
    -- 2095: add.s32 %r755, %r751, 1
    let r1061 : BitVec 64 := (addi (d.w 1057) 1)
    -- 2096: setp.eq.b32 %p47, %r755, 3
    let p47 : Bool := (scmpi .eq .b r1061 3)
    -- 2097: selp.b32 %r756, 0, %r755, %p47
    let r1062 : BitVec 64 := (sel p47 (i32 0) r1061)
    -- 2098: selp.b32 %r757, 1, 0, %p47
    let r1063 : BitVec 64 := (sel p47 (i32 1) (i32 0))
    -- 2099: xor.b32 %r746, %r744, %r757
    let r1052 : BitVec 64 := (xor32 (d.w 1050) r1063)
    -- 2100: shl.b32 %r758, %r756, 3
    let r1064 : BitVec 64 := (shl r1062 3)
    -- 2101: add.s32 %r759, %r748, %r758
    let r1065 : BitVec 64 := (add32 (d.w 1054) r1064)
    -- 2102: add.s32 %r745, %r759, 98328
    let r1051 : BitVec 64 := (addi r1065 98328)
    ⟨.mbarWait 6, setW [(1052, r1052), (1051, r1051)] d.w, d.p, d.x⟩
  else
    ⟨.mbarWait 5, d.w, d.p, d.x⟩

/-- After `mbarWait_6` (2103: `mbarrier.try_wait.parity.shared::cta.b64 P1, [%r7…`). -/
@[expose]
def after_mbarWait_6 (L : Launch) (g : Nat) (d : D) (ok : Bool) : D :=
  if ok then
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
    ⟨.mbarWait 6, d.w, d.p, d.x⟩

/-- After `mbarWait_7` (2144: `mbarrier.try_wait.parity.shared::cta.b64 P1, [%r8…`). -/
@[expose]
def after_mbarWait_7 (L : Launch) (g : Nat) (d : D) (ok : Bool) : D :=
  if ok then
    if (d.p 71) then
      -- 2149: mov.u32 %r1617, %tid.x
      let r1923 : BitVec 64 := (sreg ((L.tidOf g).get .x))
      -- 2150: shr.u32 %r1618, %r1617, 5
      let r1924 : BitVec 64 := (shru r1923 5)
      -- 2151: shl.b32 %r1619, %r1618, 8
      let r1925 : BitVec 64 := (shl r1924 8)
      -- 2152: shl.b32 %r1620, %r1617, 3
      let r1926 : BitVec 64 := (shl r1923 3)
      -- 2153: and.b32 %r1621, %r1620, 56
      let r1927 : BitVec 64 := (andi r1926 56)
      -- 2154: shl.b32 %r1622, %r1617, 2
      let r1928 : BitVec 64 := (shl r1923 2)
      -- 2155: and.b32 %r1623, %r1622, 64
      let r1929 : BitVec 64 := (andi r1928 64)
      -- 2156: or.b32 %r1624, %r1621, %r1623
      let r1930 : BitVec 64 := (or32 r1927 r1929)
      -- 2157: shr.u32 %r1625, %r1617, 3
      let r1931 : BitVec 64 := (shru r1923 3)
      -- 2158: and.b32 %r1626, %r1625, 1
      let r1932 : BitVec 64 := (andi r1931 1)
      -- 2159: shl.b32 %r1627, %r1617, 7
      let r1933 : BitVec 64 := (shl r1923 7)
      -- 2160: and.b32 %r1628, %r1627, 1024
      let r1934 : BitVec 64 := (andi r1933 1024)
      -- 2161: or.b32 %r1629, %r1624, %r1628
      let r1935 : BitVec 64 := (or32 r1930 r1934)
      -- 2162: add.s32 %r1630, %r1619, %r1629
      let r1936 : BitVec 64 := (add32 r1925 r1935)
      -- 2163: shl.b32 %r1631, %r1630, 1
      let r1937 : BitVec 64 := (shl r1936 1)
      -- 2164: mov.b32 %r1632, shared_mem
      let r1938 : BitVec 64 := (sreg L.sharedBase)
      -- 2165: add.s32 %r854, %r1632, %r1631
      let r1160 : BitVec 64 := (add32 r1938 r1937)
      -- 2166: add.s32 %r1610, %r854, 28928
      let r1916 : BitVec 64 := (addi r1160 28928)
      -- 2167: add.s32 %r1581, %r854, 24832
      let r1887 : BitVec 64 := (addi r1160 24832)
      -- 2168: add.s32 %r1551, %r854, 20736
      let r1857 : BitVec 64 := (addi r1160 20736)
      -- 2169: add.s32 %r1521, %r854, 16640
      let r1827 : BitVec 64 := (addi r1160 16640)
      -- 2170: add.s32 %r1491, %r854, 12544
      let r1797 : BitVec 64 := (addi r1160 12544)
      -- 2171: add.s32 %r1461, %r854, 8448
      let r1767 : BitVec 64 := (addi r1160 8448)
      -- 2172: add.s32 %r1431, %r854, 4352
      let r1737 : BitVec 64 := (addi r1160 4352)
      -- 2173: add.s32 %r1161, %r854, 28672
      let r1467 : BitVec 64 := (addi r1160 28672)
      -- 2174: add.s32 %r1110, %r854, 24576
      let r1416 : BitVec 64 := (addi r1160 24576)
      -- 2175: add.s32 %r1059, %r854, 20480
      let r1365 : BitVec 64 := (addi r1160 20480)
      -- 2176: add.s32 %r1008, %r854, 16384
      let r1314 : BitVec 64 := (addi r1160 16384)
      -- 2177: add.s32 %r957, %r854, 12288
      let r1263 : BitVec 64 := (addi r1160 12288)
      -- 2178: add.s32 %r906, %r854, 8192
      let r1212 : BitVec 64 := (addi r1160 8192)
      -- 2179: add.s32 %r871, %r854, 4096
      let r1177 : BitVec 64 := (addi r1160 4096)
      -- 2180: add.s32 %r855, %r854, 256
      let r1161 : BitVec 64 := (addi r1160 256)
      -- 2181: setp.lt.u32 %p72, %r1617, 128
      let p72 : Bool := (scmpi .lt .u r1923 128)
      -- 2182: shl.b32 %r1633, %r1802, 3
      let r1939 : BitVec 64 := (shl (d.w 2108) 3)
      -- 2183: add.s32 %r1634, %r1632, %r1633
      let r1940 : BitVec 64 := (add32 r1938 r1939)
      -- 2184: add.s32 %r850, %r1634, 98304
      let r1156 : BitVec 64 := (addi r1940 98304)
      -- 2185: mov.b32 %r851, 10000000
      let r1157 : BitVec 64 := (i32 10000000)
      ⟨.mbarWait 8, setW [(1923, r1923), (1924, r1924), (1932, r1932), (1935, r1935), (1938, r1938),
            (1160, r1160), (1916, r1916), (1887, r1887), (1857, r1857), (1827, r1827), (1797,
              r1797), (1767, r1767), (1737, r1737), (1467, r1467), (1416, r1416), (1365, r1365), (
              1314, r1314), (1263, r1263), (1212, r1212), (1177, r1177), (1161, r1161), (1939,
              r1939), (1940, r1940), (1156, r1156), (1157, r1157)] d.w, setP [(72, p72)] d.p, d.x⟩
    else
      ⟨.trap 8, d.w, d.p, d.x⟩
  else
    ⟨.mbarWait 7, d.w, d.p, d.x⟩

/-- After `mbarWait_8` (2186: `mbarrier.try_wait.parity.shared::cta.b64 P1, [%r8…`). -/
@[expose]
def after_mbarWait_8 (L : Launch) (g : Nat) (d : D) (ok : Bool) : D :=
  if ok then
    -- 2189: mad.lo.s32 %r1635, %r1802, 18040, %r1634
    let r1941 : BitVec 64 := (mad32 (d.w 2108) (i32 18040) (d.w 1940))
    -- 2190: shl.b32 %r1636, %r1617, 4
    let r1942 : BitVec 64 := (shl (d.w 1923) 4)
    -- 2191: and.b32 %r1637, %r1636, 496
    let r1943 : BitVec 64 := (andi r1942 496)
    -- 2192: add.s32 %r1638, %r1635, %r1637
    let r1944 : BitVec 64 := (add32 r1941 r1943)
    -- 2193: add.s32 %r852, %r1638, 36992
    let r1158 : BitVec 64 := (addi r1944 36992)
    ⟨.matrixLoad 0, setW [(1941, r1941), (1943, r1943), (1944, r1944), (1158, r1158)] d.w, d.p, d.x⟩
  else
    ⟨.mbarWait 8, d.w, d.p, d.x⟩

/-- After `matrixLoadMx_0` (2194: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r856,%…`). -/
@[expose]
def after_matrixLoadMx_0 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2195: add.s32 %r853, %r1638, 41088
  let r1159 : BitVec 64 := (addi (d.w 1944) 41088)
  ⟨.matrixLoad 1, setW [(1159, r1159)] d.w, d.p, valueEx d.x ([1162, 1163, 1164, 1165].zip vs)⟩

/-- After `matrixLoadMx_1` (2196: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r865,%…`). -/
@[expose]
def after_matrixLoadMx_1 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixLoad 2, d.w, d.p, valueEx d.x ([1171, 1172, 1173, 1174].zip vs)⟩

/-- After `matrixLoadMx_2` (2197: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r860,%…`). -/
@[expose]
def after_matrixLoadMx_2 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixLoad 3, d.w, d.p, valueEx d.x ([1166, 1167, 1169, 1170].zip vs)⟩

/-- After `matrixLoadMx_3` (2198: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r872,%…`). -/
@[expose]
def after_matrixLoadMx_3 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2199: mov.b32 %r862, 0
  let r1168 : BitVec 64 := (i32 0)
  ⟨.warpMma 0, setW [(1168, r1168)] d.w, d.p, valueEx d.x ([1178, 1179, 1180, 1181].zip vs)⟩

/-- After `warpMma_0` (2200: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_0 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 1, d.w, d.p, valueEx d.x ([1188, 1189, 1190, 1191].zip vs)⟩

/-- After `warpMma_1` (2201: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_1 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 2, d.w, d.p, valueEx d.x ([1194, 1195, 1196, 1197].zip vs)⟩

/-- After `warpMma_2` (2202: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_2 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 3, d.w, d.p, valueEx d.x ([1202, 1203, 1204, 1205].zip vs)⟩

/-- After `warpMma_3` (2203: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_3 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2204: add.s32 %r869, %r1638, 37504
  let r1175 : BitVec 64 := (addi (d.w 1944) 37504)
  ⟨.matrixLoad 4, setW [(1175, r1175)] d.w, d.p, valueEx d.x ([1206, 1207, 1208, 1209].zip vs)⟩

/-- After `matrixLoadMx_4` (2205: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r876,%…`). -/
@[expose]
def after_matrixLoadMx_4 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2206: add.s32 %r870, %r1638, 41600
  let r1176 : BitVec 64 := (addi (d.w 1944) 41600)
  ⟨.matrixLoad 5, setW [(1176, r1176)] d.w, d.p, valueEx d.x ([1182, 1183, 1184, 1185].zip vs)⟩

/-- After `matrixLoadMx_5` (2207: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r892,%…`). -/
@[expose]
def after_matrixLoadMx_5 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixLoad 6, d.w, d.p, valueEx d.x ([1198, 1199, 1200, 1201].zip vs)⟩

/-- After `matrixLoadMx_6` (2208: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r880,%…`). -/
@[expose]
def after_matrixLoadMx_6 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 4, d.w, d.p, valueEx d.x ([1186, 1187, 1192, 1193].zip vs)⟩

/-- After `warpMma_4` (2209: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_4 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 5, d.w, d.p, valueEx d.x ([1215, 1216, 1217, 1218].zip vs)⟩

/-- After `warpMma_5` (2210: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_5 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 6, d.w, d.p, valueEx d.x ([1221, 1222, 1223, 1224].zip vs)⟩

/-- After `warpMma_6` (2211: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_6 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 7, d.w, d.p, valueEx d.x ([1225, 1226, 1227, 1228].zip vs)⟩

/-- After `warpMma_7` (2212: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_7 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixLoad 7, d.w, d.p, valueEx d.x ([1229, 1230, 1231, 1232].zip vs)⟩

/-- After `matrixLoadMx_7` (2213: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r907,%…`). -/
@[expose]
def after_matrixLoadMx_7 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 8, d.w, d.p, valueEx d.x ([1213, 1214, 1219, 1220].zip vs)⟩

/-- After `warpMma_8` (2214: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_8 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 9, d.w, d.p, valueEx d.x ([1239, 1240, 1241, 1242].zip vs)⟩

/-- After `warpMma_9` (2215: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_9 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 10, d.w, d.p, valueEx d.x ([1245, 1246, 1247, 1248].zip vs)⟩

/-- After `warpMma_10` (2216: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_10 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 11, d.w, d.p, valueEx d.x ([1253, 1254, 1255, 1256].zip vs)⟩

/-- After `warpMma_11` (2217: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_11 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2218: add.s32 %r904, %r1638, 38016
  let r1210 : BitVec 64 := (addi (d.w 1944) 38016)
  ⟨.matrixLoad 8, setW [(1210, r1210)] d.w, d.p, valueEx d.x ([1257, 1258, 1259, 1260].zip vs)⟩

/-- After `matrixLoadMx_8` (2219: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r927,%…`). -/
@[expose]
def after_matrixLoadMx_8 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2220: add.s32 %r905, %r1638, 42112
  let r1211 : BitVec 64 := (addi (d.w 1944) 42112)
  ⟨.matrixLoad 9, setW [(1211, r1211)] d.w, d.p, valueEx d.x ([1233, 1234, 1235, 1236].zip vs)⟩

/-- After `matrixLoadMx_9` (2221: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r943,%…`). -/
@[expose]
def after_matrixLoadMx_9 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixLoad 10, d.w, d.p, valueEx d.x ([1249, 1250, 1251, 1252].zip vs)⟩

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

/-- After `matrixLoadMx_10` (2222: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r931,%…`). -/
@[expose]
def after_matrixLoadMx_10 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 12, d.w, d.p, valueEx d.x ([1237, 1238, 1243, 1244].zip vs)⟩

/-- After `warpMma_12` (2223: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_12 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 13, d.w, d.p, valueEx d.x ([1266, 1267, 1268, 1269].zip vs)⟩

/-- After `warpMma_13` (2224: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_13 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 14, d.w, d.p, valueEx d.x ([1272, 1273, 1274, 1275].zip vs)⟩

/-- After `warpMma_14` (2225: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_14 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 15, d.w, d.p, valueEx d.x ([1276, 1277, 1278, 1279].zip vs)⟩

/-- After `warpMma_15` (2226: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_15 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixLoad 11, d.w, d.p, valueEx d.x ([1280, 1281, 1282, 1283].zip vs)⟩

/-- After `matrixLoadMx_11` (2227: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r958,%…`). -/
@[expose]
def after_matrixLoadMx_11 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 16, d.w, d.p, valueEx d.x ([1264, 1265, 1270, 1271].zip vs)⟩

/-- After `warpMma_16` (2228: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_16 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 17, d.w, d.p, valueEx d.x ([1290, 1291, 1292, 1293].zip vs)⟩

/-- After `warpMma_17` (2229: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_17 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 18, d.w, d.p, valueEx d.x ([1296, 1297, 1298, 1299].zip vs)⟩

/-- After `warpMma_18` (2230: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_18 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 19, d.w, d.p, valueEx d.x ([1304, 1305, 1306, 1307].zip vs)⟩

/-- After `warpMma_19` (2231: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_19 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2232: add.s32 %r955, %r1638, 38528
  let r1261 : BitVec 64 := (addi (d.w 1944) 38528)
  ⟨.matrixLoad 12, setW [(1261, r1261)] d.w, d.p, valueEx d.x ([1308, 1309, 1310, 1311].zip vs)⟩

/-- After `matrixLoadMx_12` (2233: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r978,%…`). -/
@[expose]
def after_matrixLoadMx_12 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2234: add.s32 %r956, %r1638, 42624
  let r1262 : BitVec 64 := (addi (d.w 1944) 42624)
  ⟨.matrixLoad 13, setW [(1262, r1262)] d.w, d.p, valueEx d.x ([1284, 1285, 1286, 1287].zip vs)⟩

/-- After `matrixLoadMx_13` (2235: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r994,%…`). -/
@[expose]
def after_matrixLoadMx_13 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixLoad 14, d.w, d.p, valueEx d.x ([1300, 1301, 1302, 1303].zip vs)⟩

/-- After `matrixLoadMx_14` (2236: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r982,%…`). -/
@[expose]
def after_matrixLoadMx_14 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 20, d.w, d.p, valueEx d.x ([1288, 1289, 1294, 1295].zip vs)⟩

/-- After `warpMma_20` (2237: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_20 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 21, d.w, d.p, valueEx d.x ([1317, 1318, 1319, 1320].zip vs)⟩

/-- After `warpMma_21` (2238: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_21 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 22, d.w, d.p, valueEx d.x ([1323, 1324, 1325, 1326].zip vs)⟩

/-- After `warpMma_22` (2239: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_22 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 23, d.w, d.p, valueEx d.x ([1327, 1328, 1329, 1330].zip vs)⟩

/-- After `warpMma_23` (2240: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_23 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixLoad 15, d.w, d.p, valueEx d.x ([1331, 1332, 1333, 1334].zip vs)⟩

/-- After `matrixLoadMx_15` (2241: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1009,…`). -/
@[expose]
def after_matrixLoadMx_15 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 24, d.w, d.p, valueEx d.x ([1315, 1316, 1321, 1322].zip vs)⟩

/-- After `warpMma_24` (2242: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_24 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 25, d.w, d.p, valueEx d.x ([1341, 1342, 1343, 1344].zip vs)⟩

/-- After `warpMma_25` (2243: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_25 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 26, d.w, d.p, valueEx d.x ([1347, 1348, 1349, 1350].zip vs)⟩

/-- After `warpMma_26` (2244: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_26 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 27, d.w, d.p, valueEx d.x ([1355, 1356, 1357, 1358].zip vs)⟩

/-- After `warpMma_27` (2245: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_27 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2246: add.s32 %r1006, %r1638, 39040
  let r1312 : BitVec 64 := (addi (d.w 1944) 39040)
  ⟨.matrixLoad 16, setW [(1312, r1312)] d.w, d.p, valueEx d.x ([1359, 1360, 1361, 1362].zip vs)⟩

/-- After `matrixLoadMx_16` (2247: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1029,…`). -/
@[expose]
def after_matrixLoadMx_16 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2248: add.s32 %r1007, %r1638, 43136
  let r1313 : BitVec 64 := (addi (d.w 1944) 43136)
  ⟨.matrixLoad 17, setW [(1313, r1313)] d.w, d.p, valueEx d.x ([1335, 1336, 1337, 1338].zip vs)⟩

/-- After `matrixLoadMx_17` (2249: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1045,…`). -/
@[expose]
def after_matrixLoadMx_17 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixLoad 18, d.w, d.p, valueEx d.x ([1351, 1352, 1353, 1354].zip vs)⟩

/-- After `matrixLoadMx_18` (2250: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1033,…`). -/
@[expose]
def after_matrixLoadMx_18 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 28, d.w, d.p, valueEx d.x ([1339, 1340, 1345, 1346].zip vs)⟩

/-- After `warpMma_28` (2251: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_28 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 29, d.w, d.p, valueEx d.x ([1368, 1369, 1370, 1371].zip vs)⟩

/-- After `warpMma_29` (2252: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_29 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 30, d.w, d.p, valueEx d.x ([1374, 1375, 1376, 1377].zip vs)⟩

/-- After `warpMma_30` (2253: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_30 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 31, d.w, d.p, valueEx d.x ([1378, 1379, 1380, 1381].zip vs)⟩

/-- After `warpMma_31` (2254: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_31 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixLoad 19, d.w, d.p, valueEx d.x ([1382, 1383, 1384, 1385].zip vs)⟩

/-- After `matrixLoadMx_19` (2255: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1060,…`). -/
@[expose]
def after_matrixLoadMx_19 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 32, d.w, d.p, valueEx d.x ([1366, 1367, 1372, 1373].zip vs)⟩

/-- After `warpMma_32` (2256: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_32 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 33, d.w, d.p, valueEx d.x ([1392, 1393, 1394, 1395].zip vs)⟩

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

/-- After `warpMma_33` (2257: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_33 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 34, d.w, d.p, valueEx d.x ([1398, 1399, 1400, 1401].zip vs)⟩

/-- After `warpMma_34` (2258: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_34 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 35, d.w, d.p, valueEx d.x ([1406, 1407, 1408, 1409].zip vs)⟩

/-- After `warpMma_35` (2259: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_35 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2260: add.s32 %r1057, %r1638, 39552
  let r1363 : BitVec 64 := (addi (d.w 1944) 39552)
  ⟨.matrixLoad 20, setW [(1363, r1363)] d.w, d.p, valueEx d.x ([1410, 1411, 1412, 1413].zip vs)⟩

/-- After `matrixLoadMx_20` (2261: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1080,…`). -/
@[expose]
def after_matrixLoadMx_20 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2262: add.s32 %r1058, %r1638, 43648
  let r1364 : BitVec 64 := (addi (d.w 1944) 43648)
  ⟨.matrixLoad 21, setW [(1364, r1364)] d.w, d.p, valueEx d.x ([1386, 1387, 1388, 1389].zip vs)⟩

/-- After `matrixLoadMx_21` (2263: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1096,…`). -/
@[expose]
def after_matrixLoadMx_21 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixLoad 22, d.w, d.p, valueEx d.x ([1402, 1403, 1404, 1405].zip vs)⟩

/-- After `matrixLoadMx_22` (2264: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1084,…`). -/
@[expose]
def after_matrixLoadMx_22 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 36, d.w, d.p, valueEx d.x ([1390, 1391, 1396, 1397].zip vs)⟩

/-- After `warpMma_36` (2265: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_36 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 37, d.w, d.p, valueEx d.x ([1419, 1420, 1421, 1422].zip vs)⟩

/-- After `warpMma_37` (2266: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_37 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 38, d.w, d.p, valueEx d.x ([1425, 1426, 1427, 1428].zip vs)⟩

/-- After `warpMma_38` (2267: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_38 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 39, d.w, d.p, valueEx d.x ([1429, 1430, 1431, 1432].zip vs)⟩

/-- After `warpMma_39` (2268: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_39 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixLoad 23, d.w, d.p, valueEx d.x ([1433, 1434, 1435, 1436].zip vs)⟩

/-- After `matrixLoadMx_23` (2269: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1111,…`). -/
@[expose]
def after_matrixLoadMx_23 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 40, d.w, d.p, valueEx d.x ([1417, 1418, 1423, 1424].zip vs)⟩

/-- After `warpMma_40` (2270: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_40 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 41, d.w, d.p, valueEx d.x ([1443, 1444, 1445, 1446].zip vs)⟩

/-- After `warpMma_41` (2271: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_41 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 42, d.w, d.p, valueEx d.x ([1449, 1450, 1451, 1452].zip vs)⟩

/-- After `warpMma_42` (2272: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_42 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 43, d.w, d.p, valueEx d.x ([1457, 1458, 1459, 1460].zip vs)⟩

/-- After `warpMma_43` (2273: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_43 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2274: add.s32 %r1108, %r1638, 40064
  let r1414 : BitVec 64 := (addi (d.w 1944) 40064)
  ⟨.matrixLoad 24, setW [(1414, r1414)] d.w, d.p, valueEx d.x ([1461, 1462, 1463, 1464].zip vs)⟩

/-- After `matrixLoadMx_24` (2275: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1131,…`). -/
@[expose]
def after_matrixLoadMx_24 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2276: add.s32 %r1109, %r1638, 44160
  let r1415 : BitVec 64 := (addi (d.w 1944) 44160)
  ⟨.matrixLoad 25, setW [(1415, r1415)] d.w, d.p, valueEx d.x ([1437, 1438, 1439, 1440].zip vs)⟩

/-- After `matrixLoadMx_25` (2277: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1147,…`). -/
@[expose]
def after_matrixLoadMx_25 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixLoad 26, d.w, d.p, valueEx d.x ([1453, 1454, 1455, 1456].zip vs)⟩

/-- After `matrixLoadMx_26` (2278: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1135,…`). -/
@[expose]
def after_matrixLoadMx_26 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 44, d.w, d.p, valueEx d.x ([1441, 1442, 1447, 1448].zip vs)⟩

/-- After `warpMma_44` (2279: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_44 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 45, d.w, d.p, valueEx d.x ([1470, 1471, 1472, 1473].zip vs)⟩

/-- After `warpMma_45` (2280: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_45 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 46, d.w, d.p, valueEx d.x ([1476, 1477, 1478, 1479].zip vs)⟩

/-- After `warpMma_46` (2281: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_46 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 47, d.w, d.p, valueEx d.x ([1480, 1481, 1482, 1483].zip vs)⟩

/-- After `warpMma_47` (2282: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_47 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixLoad 27, d.w, d.p, valueEx d.x ([1484, 1485, 1486, 1487].zip vs)⟩

/-- After `matrixLoadMx_27` (2283: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1162,…`). -/
@[expose]
def after_matrixLoadMx_27 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 48, d.w, d.p, valueEx d.x ([1468, 1469, 1474, 1475].zip vs)⟩

/-- After `warpMma_48` (2284: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_48 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 49, d.w, d.p, valueEx d.x ([1498, 1499, 1500, 1501].zip vs)⟩

/-- After `warpMma_49` (2285: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_49 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 50, d.w, d.p, valueEx d.x ([1508, 1509, 1510, 1511].zip vs)⟩

/-- After `warpMma_50` (2286: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_50 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 51, d.w, d.p, valueEx d.x ([1516, 1517, 1518, 1519].zip vs)⟩

/-- After `warpMma_51` (2287: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_51 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2288: add.s32 %r1159, %r1638, 40576
  let r1465 : BitVec 64 := (addi (d.w 1944) 40576)
  ⟨.matrixLoad 28, setW [(1465, r1465)] d.w, d.p, valueEx d.x ([1520, 1521, 1522, 1523].zip vs)⟩

/-- After `matrixLoadMx_28` (2289: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1186,…`). -/
@[expose]
def after_matrixLoadMx_28 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2290: add.s32 %r1160, %r1638, 44672
  let r1466 : BitVec 64 := (addi (d.w 1944) 44672)
  ⟨.matrixLoad 29, setW [(1466, r1466)] d.w, d.p, valueEx d.x ([1492, 1493, 1494, 1495].zip vs)⟩

/-- After `matrixLoadMx_29` (2291: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1206,…`). -/
@[expose]
def after_matrixLoadMx_29 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixLoad 30, d.w, d.p, valueEx d.x ([1512, 1513, 1514, 1515].zip vs)⟩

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

/-- After `matrixLoadMx_30` (2292: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1190,…`). -/
@[expose]
def after_matrixLoadMx_30 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 52, d.w, d.p, valueEx d.x ([1496, 1497, 1506, 1507].zip vs)⟩

/-- After `warpMma_52` (2293: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_52 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 53, d.w, d.p, valueEx d.x ([1530, 1531, 1532, 1533].zip vs)⟩

/-- After `warpMma_53` (2294: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_53 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 54, d.w, d.p, valueEx d.x ([1540, 1541, 1542, 1543].zip vs)⟩

/-- After `warpMma_54` (2295: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_54 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 55, d.w, d.p, valueEx d.x ([1544, 1545, 1546, 1547].zip vs)⟩

/-- After `warpMma_55` (2296: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_55 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixLoad 31, d.w, d.p, valueEx d.x ([1548, 1549, 1550, 1551].zip vs)⟩

/-- After `matrixLoadMx_31` (2297: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1222,…`). -/
@[expose]
def after_matrixLoadMx_31 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 56, d.w, d.p, valueEx d.x ([1528, 1529, 1538, 1539].zip vs)⟩

/-- After `warpMma_56` (2298: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_56 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 57, d.w, d.p, valueEx d.x ([1488, 1489, 1490, 1491].zip vs)⟩

/-- After `warpMma_57` (2299: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_57 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 58, d.w, d.p, valueEx d.x ([1502, 1503, 1504, 1505].zip vs)⟩

/-- After `warpMma_58` (2300: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_58 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 59, d.w, d.p, valueEx d.x ([1630, 1631, 1632, 1633].zip vs)⟩

/-- After `warpMma_59` (2301: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_59 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 60, d.w, d.p, valueEx d.x ([1636, 1637, 1638, 1639].zip vs)⟩

/-- After `warpMma_60` (2302: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_60 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 61, d.w, d.p, valueEx d.x ([1524, 1525, 1526, 1527].zip vs)⟩

/-- After `warpMma_61` (2303: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_61 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 62, d.w, d.p, valueEx d.x ([1534, 1535, 1536, 1537].zip vs)⟩

/-- After `warpMma_62` (2304: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_62 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 63, d.w, d.p, valueEx d.x ([1654, 1655, 1656, 1657].zip vs)⟩

/-- After `warpMma_63` (2305: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_63 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2306: shl.b32 %r1639, %r1618, 10
  let r1945 : BitVec 64 := (shl (d.w 1924) 10)
  -- 2307: add.s32 %r1640, %r1638, %r1639
  let r1946 : BitVec 64 := (add32 (d.w 1944) r1945)
  -- 2308: add.s32 %r1250, %r1640, 32768
  let r1556 : BitVec 64 := (addi r1946 32768)
  ⟨.matrixLoad 32, setW [(1945, r1945), (1946, r1946), (1556, r1556)] d.w, d.p, valueEx d.x
      ([1660, 1661, 1662, 1663].zip vs)⟩

/-- After `matrixLoadMx_32` (2309: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1246,…`). -/
@[expose]
def after_matrixLoadMx_32 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2310: add.s32 %r1255, %r1640, 33280
  let r1561 : BitVec 64 := (addi (d.w 1946) 33280)
  ⟨.matrixLoad 33, setW [(1561, r1561)] d.w, d.p, valueEx d.x ([1552, 1553, 1554, 1555].zip vs)⟩

/-- After `matrixLoadMx_33` (2311: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1251,…`). -/
@[expose]
def after_matrixLoadMx_33 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2312: add.s32 %r1256, %r1638, 49792
  let r1562 : BitVec 64 := (addi (d.w 1944) 49792)
  ⟨.matrixLoad 34, setW [(1562, r1562)] d.w, d.p, valueEx d.x ([1557, 1558, 1559, 1560].zip vs)⟩

/-- After `matrixLoadMx_34` (2313: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1273,…`). -/
@[expose]
def after_matrixLoadMx_34 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2314: add.s32 %r1642, %r1635, %r1641
  let r1948 : BitVec 64 := (add32 (d.w 1941) (d.w 1947))
  ⟨.load 159, setW [(1948, r1948)] d.w, d.p, valueEx d.x ([1579, 1580, 1581, 1582].zip vs)⟩

/-- After `load_159` (2315: `ld.shared.b16 %r1643, [%r1642+36864]`). -/
@[expose]
def after_load_159 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 160, d.w, d.p, valueEx (valueEx d.x [(1949, v)])
      (Run.r2316_facts1 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(1949, v)]⟩))⟩

/-- After `load_160` (2321: `ld.shared.b16 %r1647, [%r1642+36880]`). -/
@[expose]
def after_load_160 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.matrixMove 0, d.w, d.p, valueEx (valueEx d.x [(1953, v)])
      (Run.r2322_facts10 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(1953, v)]⟩))⟩

/-- After `matrixMove_0` (2375: `movmatrix.sync.aligned.m8n8.trans.b16 %r1277, %r1…`). -/
@[expose]
def after_matrixMove_0 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixMove 1, d.w, d.p, valueEx d.x ([1583].zip vs)⟩

/-- After `matrixMove_1` (2376: `movmatrix.sync.aligned.m8n8.trans.b16 %r1278, %r1…`). -/
@[expose]
def after_matrixMove_1 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixMove 2, d.w, d.p, valueEx d.x ([1584].zip vs)⟩

/-- After `matrixMove_2` (2377: `movmatrix.sync.aligned.m8n8.trans.b16 %r1279, %r1…`). -/
@[expose]
def after_matrixMove_2 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixMove 3, d.w, d.p, valueEx d.x ([1585].zip vs)⟩

/-- After `matrixMove_3` (2378: `movmatrix.sync.aligned.m8n8.trans.b16 %r1280, %r1…`). -/
@[expose]
def after_matrixMove_3 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 64, d.w, d.p, valueEx d.x ([1586].zip vs)⟩

/-- After `warpMma_64` (2379: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_64 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 65, d.w, d.p, valueEx d.x ([1587, 1588, 1589, 1590].zip vs)⟩

/-- After `warpMma_65` (2380: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_65 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixMove 4, d.w, d.p, valueEx (valueEx d.x ([1591, 1592, 1593, 1594].zip vs)) (
        Run.r2381_facts10
        (valueOf ⟨d.site, d.w, d.p, valueEx d.x ([1591, 1592, 1593, 1594].zip vs)⟩))⟩

/-- After `matrixMove_4` (2441: `movmatrix.sync.aligned.m8n8.trans.b16 %r1301, %r1…`). -/
@[expose]
def after_matrixMove_4 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixMove 5, d.w, d.p, valueEx d.x ([1607].zip vs)⟩

/-- After `matrixMove_5` (2442: `movmatrix.sync.aligned.m8n8.trans.b16 %r1302, %r1…`). -/
@[expose]
def after_matrixMove_5 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixMove 6, d.w, d.p, valueEx d.x ([1608].zip vs)⟩

/-- After `matrixMove_6` (2443: `movmatrix.sync.aligned.m8n8.trans.b16 %r1303, %r1…`). -/
@[expose]
def after_matrixMove_6 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixMove 7, d.w, d.p, valueEx d.x ([1609].zip vs)⟩

/-- After `matrixMove_7` (2444: `movmatrix.sync.aligned.m8n8.trans.b16 %r1304, %r1…`). -/
@[expose]
def after_matrixMove_7 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 66, d.w, d.p, valueEx d.x ([1610].zip vs)⟩

/-- After `warpMma_66` (2445: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_66 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 67, d.w, d.p, valueEx d.x ([1611, 1612, 1613, 1614].zip vs)⟩

/-- After `warpMma_67` (2446: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_67 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2459: add.s32 %r1313, %r1638, 50304
  let r1619 : BitVec 64 := (addi (d.w 1944) 50304)
  ⟨.matrixLoad 35, setW [(1619, r1619)] d.w, d.p, valueEx
      (valueEx d.x ([1615, 1616, 1617, 1618].zip vs)) (Run.r2447_facts1
        (valueOf ⟨d.site, d.w, d.p, valueEx d.x ([1615, 1616, 1617, 1618].zip vs)⟩))⟩

/-- After `matrixLoadMx_35` (2460: `ldmatrix.sync.aligned.x4.m8n8.shared.b16 {%r1318,…`). -/
@[expose]
def after_matrixLoadMx_35 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixMove 8, d.w, d.p, valueEx d.x ([1624, 1625, 1626, 1627].zip vs)⟩

/-- After `matrixMove_8` (2461: `movmatrix.sync.aligned.m8n8.trans.b16 %r1322, %r1…`). -/
@[expose]
def after_matrixMove_8 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixMove 9, d.w, d.p, valueEx d.x ([1628].zip vs)⟩

/-- After `matrixMove_9` (2462: `movmatrix.sync.aligned.m8n8.trans.b16 %r1323, %r1…`). -/
@[expose]
def after_matrixMove_9 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixMove 10, d.w, d.p, valueEx d.x ([1629].zip vs)⟩

/-- After `matrixMove_10` (2463: `movmatrix.sync.aligned.m8n8.trans.b16 %r1328, %r1…`). -/
@[expose]
def after_matrixMove_10 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixMove 11, d.w, d.p, valueEx d.x ([1634].zip vs)⟩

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

/-- After `matrixMove_11` (2464: `movmatrix.sync.aligned.m8n8.trans.b16 %r1329, %r1…`). -/
@[expose]
def after_matrixMove_11 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 68, d.w, d.p, valueEx d.x ([1635].zip vs)⟩

/-- After `warpMma_68` (2465: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_68 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 69, d.w, d.p, valueEx d.x ([1640, 1641, 1642, 1643].zip vs)⟩

/-- After `warpMma_69` (2466: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_69 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixMove 12, d.w, d.p, valueEx (valueEx d.x ([1644, 1645, 1646, 1647].zip vs)) (
        Run.r2467_facts1
        (valueOf ⟨d.site, d.w, d.p, valueEx d.x ([1644, 1645, 1646, 1647].zip vs)⟩))⟩

/-- After `matrixMove_12` (2479: `movmatrix.sync.aligned.m8n8.trans.b16 %r1346, %r1…`). -/
@[expose]
def after_matrixMove_12 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixMove 13, d.w, d.p, valueEx d.x ([1652].zip vs)⟩

/-- After `matrixMove_13` (2480: `movmatrix.sync.aligned.m8n8.trans.b16 %r1347, %r1…`). -/
@[expose]
def after_matrixMove_13 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixMove 14, d.w, d.p, valueEx d.x ([1653].zip vs)⟩

/-- After `matrixMove_14` (2481: `movmatrix.sync.aligned.m8n8.trans.b16 %r1352, %r1…`). -/
@[expose]
def after_matrixMove_14 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.matrixMove 15, d.w, d.p, valueEx d.x ([1658].zip vs)⟩

/-- After `matrixMove_15` (2482: `movmatrix.sync.aligned.m8n8.trans.b16 %r1353, %r1…`). -/
@[expose]
def after_matrixMove_15 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 70, d.w, d.p, valueEx d.x ([1659].zip vs)⟩

/-- After `warpMma_70` (2483: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_70 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 71, d.w, d.p, valueEx d.x ([1664, 1665, 1666, 1667].zip vs)⟩

/-- After `warpMma_71` (2484: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_71 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2497: shl.b32 %r1699, %r1804, 3
  let r2005 : BitVec 64 := (shl (d.w 2110) 3)
  -- 2498: add.s32 %r1700, %r1632, %r1699
  let r2006 : BitVec 64 := (add32 (d.w 1938) r2005)
  -- 2499: mad.lo.s32 %r1701, %r1804, 4088, %r1700
  let r2007 : BitVec 64 := (mad32 (d.w 2110) (i32 4088) r2006)
  -- 2500: or.b32 %r1702, %r1639, %r1637
  let r2008 : BitVec 64 := (or32 (d.w 1945) (d.w 1943))
  -- 2501: add.s32 %r1703, %r1701, %r1702
  let r2009 : BitVec 64 := (add32 r2007 r2008)
  -- 2502: add.s32 %r1366, %r1703, 86912
  let r1672 : BitVec 64 := (addi r2009 86912)
  ⟨.matrixStore 0, setW [(2005, r2005), (2009, r2009), (1672, r1672)] d.w, d.p, valueEx
      (valueEx d.x ([1668, 1669, 1670, 1671].zip vs)) (Run.r2485_facts1
        (valueOf ⟨d.site, d.w, d.p, valueEx d.x ([1668, 1669, 1670, 1671].zip vs)⟩))⟩

/-- After `matrixStoreWr_0` (2503: `stmatrix.sync.aligned.x4.m8n8.shared.b16 [%r1366]…`). -/
@[expose]
def after_matrixStoreWr_0 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2504: add.s32 %r1371, %r1703, 87424
  let r1677 : BitVec 64 := (addi (d.w 2009) 87424)
  ⟨.matrixStore 1, setW [(1677, r1677)] d.w, d.p, d.x⟩

/-- After `matrixStoreWr_1` (2505: `stmatrix.sync.aligned.x4.m8n8.shared.b16 [%r1371]…`). -/
@[expose]
def after_matrixStoreWr_1 (L : Launch) (g : Nat) (d : D) : D :=
  -- 2506: mad.lo.s32 %r1704, %r1626, -896, %r1629
  let r2010 : BitVec 64 := (mad32 (d.w 1932) (i32 (-896)) (d.w 1935))
  -- 2507: shl.b32 %r1705, %r1704, 1
  let r2011 : BitVec 64 := (shl r2010 1)
  -- 2508: add.s32 %r1706, %r1635, %r1705
  let r2012 : BitVec 64 := (add32 (d.w 1941) r2011)
  -- 2509: add.s32 %r1376, %r1706, 45184
  let r1682 : BitVec 64 := (addi r2012 45184)
  ⟨.matrixLoad 36, setW [(2012, r2012), (1682, r1682)] d.w, d.p, d.x⟩

/-- After `matrixLoadMx_36` (2510: `ldmatrix.sync.aligned.x4.trans.m8n8.shared.b16 {%…`). -/
@[expose]
def after_matrixLoadMx_36 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2511: and.b32 %r1707, %r1617, 28
  let r2013 : BitVec 64 := (andi (d.w 1923) 28)
  -- 2512: add.s32 %r1708, %r1635, %r1707
  let r2014 : BitVec 64 := (add32 (d.w 1941) r2013)
  ⟨.load 161, setW [(2014, r2014)] d.w, d.p, valueEx d.x ([1687, 1688, 1689, 1690].zip vs)⟩

/-- After `load_161` (2513: `ld.shared.b32 %r1709, [%r1708+49280]`). -/
@[expose]
def after_load_161 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 162, d.w, d.p, valueEx d.x [(2015, v)]⟩

/-- After `load_162` (2514: `ld.shared.b32 %r1710, [%r1708+49312]`). -/
@[expose]
def after_load_162 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.warpMma 72, d.w, d.p, valueEx d.x [(2016, v)]⟩

/-- After `warpMma_72` (2515: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_72 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 73, d.w, d.p, valueEx d.x ([1683, 1684, 1685, 1686].zip vs)⟩

/-- After `warpMma_73` (2516: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_73 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 74, d.w, d.p, valueEx d.x ([1691, 1692, 1693, 1694].zip vs)⟩

/-- After `warpMma_74` (2517: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_74 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 75, d.w, d.p, valueEx d.x ([1695, 1696, 1697, 1698].zip vs)⟩

/-- After `warpMma_75` (2518: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_75 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2519: add.s32 %r1397, %r1706, 45696
  let r1703 : BitVec 64 := (addi (d.w 2012) 45696)
  ⟨.matrixLoad 37, setW [(1703, r1703)] d.w, d.p, valueEx d.x ([1699, 1700, 1701, 1702].zip vs)⟩

/-- After `matrixLoadMx_37` (2520: `ldmatrix.sync.aligned.x4.trans.m8n8.shared.b16 {%…`). -/
@[expose]
def after_matrixLoadMx_37 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.load 163, d.w, d.p, valueEx d.x ([1716, 1717, 1718, 1719].zip vs)⟩

/-- After `load_163` (2521: `ld.shared.b32 %r1711, [%r1708+49344]`). -/
@[expose]
def after_load_163 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 164, d.w, d.p, valueEx d.x [(2017, v)]⟩

/-- After `load_164` (2522: `ld.shared.b32 %r1712, [%r1708+49376]`). -/
@[expose]
def after_load_164 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.matrixStore 2, d.w, d.p, valueEx (valueEx d.x [(2018, v)])
      (Run.r2523_facts2 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2018, v)]⟩))⟩

/-- After `matrixStoreWr_2` (2543: `stmatrix.sync.aligned.x4.trans.m8n8.shared.b16 [%…`). -/
@[expose]
def after_matrixStoreWr_2 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.matrixStore 3, d.w, d.p, valueEx (d.x) (Run.r2544_facts2 (valueOf ⟨d.site, d.w, d.p, d.x⟩))⟩

/-- After `matrixStoreWr_3` (2564: `stmatrix.sync.aligned.x4.trans.m8n8.shared.b16 [%…`). -/
@[expose]
def after_matrixStoreWr_3 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.warpMma 76, d.w, d.p, d.x⟩

/-- After `warpMma_76` (2565: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_76 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 77, d.w, d.p, valueEx d.x ([1712, 1713, 1714, 1715].zip vs)⟩

/-- After `warpMma_77` (2566: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_77 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 78, d.w, d.p, valueEx d.x ([1720, 1721, 1722, 1723].zip vs)⟩

/-- After `warpMma_78` (2567: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_78 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 79, d.w, d.p, valueEx d.x ([1724, 1725, 1726, 1727].zip vs)⟩

/-- After `warpMma_79` (2568: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_79 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2569: add.s32 %r1426, %r1706, 46208
  let r1732 : BitVec 64 := (addi (d.w 2012) 46208)
  ⟨.matrixLoad 38, setW [(1732, r1732)] d.w, d.p, valueEx d.x ([1728, 1729, 1730, 1731].zip vs)⟩

/-- After `matrixLoadMx_38` (2570: `ldmatrix.sync.aligned.x4.trans.m8n8.shared.b16 {%…`). -/
@[expose]
def after_matrixLoadMx_38 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.load 165, d.w, d.p, valueEx d.x ([1746, 1747, 1748, 1749].zip vs)⟩

/-- After `load_165` (2571: `ld.shared.b32 %r1713, [%r1708+49408]`). -/
@[expose]
def after_load_165 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 166, d.w, d.p, valueEx d.x [(2019, v)]⟩

/-- After `load_166` (2572: `ld.shared.b32 %r1714, [%r1708+49440]`). -/
@[expose]
def after_load_166 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.matrixStore 4, d.w, d.p, valueEx (valueEx d.x [(2020, v)])
      (Run.r2573_facts2 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2020, v)]⟩))⟩

/-- After `matrixStoreWr_4` (2593: `stmatrix.sync.aligned.x4.trans.m8n8.shared.b16 [%…`). -/
@[expose]
def after_matrixStoreWr_4 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.matrixStore 5, d.w, d.p, valueEx (d.x) (Run.r2594_facts2 (valueOf ⟨d.site, d.w, d.p, d.x⟩))⟩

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

/-- After `matrixStoreWr_5` (2614: `stmatrix.sync.aligned.x4.trans.m8n8.shared.b16 [%…`). -/
@[expose]
def after_matrixStoreWr_5 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.warpMma 80, d.w, d.p, d.x⟩

/-- After `warpMma_80` (2615: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_80 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 81, d.w, d.p, valueEx d.x ([1742, 1743, 1744, 1745].zip vs)⟩

/-- After `warpMma_81` (2616: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_81 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 82, d.w, d.p, valueEx d.x ([1750, 1751, 1752, 1753].zip vs)⟩

/-- After `warpMma_82` (2617: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_82 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 83, d.w, d.p, valueEx d.x ([1754, 1755, 1756, 1757].zip vs)⟩

/-- After `warpMma_83` (2618: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_83 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2619: add.s32 %r1456, %r1706, 46720
  let r1762 : BitVec 64 := (addi (d.w 2012) 46720)
  ⟨.matrixLoad 39, setW [(1762, r1762)] d.w, d.p, valueEx d.x ([1758, 1759, 1760, 1761].zip vs)⟩

/-- After `matrixLoadMx_39` (2620: `ldmatrix.sync.aligned.x4.trans.m8n8.shared.b16 {%…`). -/
@[expose]
def after_matrixLoadMx_39 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.load 167, d.w, d.p, valueEx d.x ([1776, 1777, 1778, 1779].zip vs)⟩

/-- After `load_167` (2621: `ld.shared.b32 %r1715, [%r1708+49472]`). -/
@[expose]
def after_load_167 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 168, d.w, d.p, valueEx d.x [(2021, v)]⟩

/-- After `load_168` (2622: `ld.shared.b32 %r1716, [%r1708+49504]`). -/
@[expose]
def after_load_168 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.matrixStore 6, d.w, d.p, valueEx (valueEx d.x [(2022, v)])
      (Run.r2623_facts2 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2022, v)]⟩))⟩

/-- After `matrixStoreWr_6` (2643: `stmatrix.sync.aligned.x4.trans.m8n8.shared.b16 [%…`). -/
@[expose]
def after_matrixStoreWr_6 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.matrixStore 7, d.w, d.p, valueEx (d.x) (Run.r2644_facts2 (valueOf ⟨d.site, d.w, d.p, d.x⟩))⟩

/-- After `matrixStoreWr_7` (2664: `stmatrix.sync.aligned.x4.trans.m8n8.shared.b16 [%…`). -/
@[expose]
def after_matrixStoreWr_7 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.warpMma 84, d.w, d.p, d.x⟩

/-- After `warpMma_84` (2665: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_84 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 85, d.w, d.p, valueEx d.x ([1772, 1773, 1774, 1775].zip vs)⟩

/-- After `warpMma_85` (2666: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_85 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 86, d.w, d.p, valueEx d.x ([1780, 1781, 1782, 1783].zip vs)⟩

/-- After `warpMma_86` (2667: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_86 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 87, d.w, d.p, valueEx d.x ([1784, 1785, 1786, 1787].zip vs)⟩

/-- After `warpMma_87` (2668: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_87 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2669: add.s32 %r1486, %r1706, 47232
  let r1792 : BitVec 64 := (addi (d.w 2012) 47232)
  ⟨.matrixLoad 40, setW [(1792, r1792)] d.w, d.p, valueEx d.x ([1788, 1789, 1790, 1791].zip vs)⟩

/-- After `matrixLoadMx_40` (2670: `ldmatrix.sync.aligned.x4.trans.m8n8.shared.b16 {%…`). -/
@[expose]
def after_matrixLoadMx_40 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.load 169, d.w, d.p, valueEx d.x ([1806, 1807, 1808, 1809].zip vs)⟩

/-- After `load_169` (2671: `ld.shared.b32 %r1717, [%r1708+49536]`). -/
@[expose]
def after_load_169 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 170, d.w, d.p, valueEx d.x [(2023, v)]⟩

/-- After `load_170` (2672: `ld.shared.b32 %r1718, [%r1708+49568]`). -/
@[expose]
def after_load_170 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.matrixStore 8, d.w, d.p, valueEx (valueEx d.x [(2024, v)])
      (Run.r2673_facts2 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2024, v)]⟩))⟩

/-- After `matrixStoreWr_8` (2693: `stmatrix.sync.aligned.x4.trans.m8n8.shared.b16 [%…`). -/
@[expose]
def after_matrixStoreWr_8 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.matrixStore 9, d.w, d.p, valueEx (d.x) (Run.r2694_facts2 (valueOf ⟨d.site, d.w, d.p, d.x⟩))⟩

/-- After `matrixStoreWr_9` (2714: `stmatrix.sync.aligned.x4.trans.m8n8.shared.b16 [%…`). -/
@[expose]
def after_matrixStoreWr_9 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.warpMma 88, d.w, d.p, d.x⟩

/-- After `warpMma_88` (2715: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_88 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 89, d.w, d.p, valueEx d.x ([1802, 1803, 1804, 1805].zip vs)⟩

/-- After `warpMma_89` (2716: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_89 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 90, d.w, d.p, valueEx d.x ([1810, 1811, 1812, 1813].zip vs)⟩

/-- After `warpMma_90` (2717: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_90 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 91, d.w, d.p, valueEx d.x ([1814, 1815, 1816, 1817].zip vs)⟩

/-- After `warpMma_91` (2718: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_91 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  -- 2719: add.s32 %r1516, %r1706, 47744
  let r1822 : BitVec 64 := (addi (d.w 2012) 47744)
  ⟨.matrixLoad 41, setW [(1822, r1822)] d.w, d.p, valueEx d.x ([1818, 1819, 1820, 1821].zip vs)⟩

/-- After `matrixLoadMx_41` (2720: `ldmatrix.sync.aligned.x4.trans.m8n8.shared.b16 {%…`). -/
@[expose]
def after_matrixLoadMx_41 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.load 171, d.w, d.p, valueEx d.x ([1836, 1837, 1838, 1839].zip vs)⟩

/-- After `load_171` (2721: `ld.shared.b32 %r1719, [%r1708+49600]`). -/
@[expose]
def after_load_171 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.load 172, d.w, d.p, valueEx d.x [(2025, v)]⟩

/-- After `load_172` (2722: `ld.shared.b32 %r1720, [%r1708+49632]`). -/
@[expose]
def after_load_172 (L : Launch) (g : Nat) (d : D) (v : Value) : D :=
  ⟨.matrixStore 10, d.w, d.p, valueEx (valueEx d.x [(2026, v)])
      (Run.r2723_facts2 (valueOf ⟨d.site, d.w, d.p, valueEx d.x [(2026, v)]⟩))⟩

/-- After `matrixStoreWr_10` (2743: `stmatrix.sync.aligned.x4.trans.m8n8.shared.b16 [%…`). -/
@[expose]
def after_matrixStoreWr_10 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.matrixStore 11, d.w, d.p, valueEx (d.x) (Run.r2744_facts2 (valueOf ⟨d.site, d.w, d.p, d.x⟩))⟩

/-- After `matrixStoreWr_11` (2764: `stmatrix.sync.aligned.x4.trans.m8n8.shared.b16 [%…`). -/
@[expose]
def after_matrixStoreWr_11 (L : Launch) (g : Nat) (d : D) : D :=
  ⟨.warpMma 92, d.w, d.p, d.x⟩

/-- After `warpMma_92` (2765: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_92 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 93, d.w, d.p, valueEx d.x ([1832, 1833, 1834, 1835].zip vs)⟩

/-- After `warpMma_93` (2766: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_93 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 94, d.w, d.p, valueEx d.x ([1840, 1841, 1842, 1843].zip vs)⟩

/-- After `warpMma_94` (2767: `mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f…`). -/
@[expose]
def after_warpMma_94 (L : Launch) (g : Nat) (d : D) (vs : List Value) : D :=
  ⟨.warpMma 95, d.w, d.p, valueEx d.x ([1844, 1845, 1846, 1847].zip vs)⟩

end

end PTX.Kernels.FlashKdaFwd.Proof.Thread

end
end

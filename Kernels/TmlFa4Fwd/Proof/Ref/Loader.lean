-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Assumptions
public import Kernels.TmlFa4Fwd.Proof.Contracts
public import Kernels.TmlFa4Fwd.Proof.Lib.Arith32
public import Lemmas.V5.Core.Values
public import Lemmas.V5.Machine

public section

/-! # Pure-PCC v5.3 loader site machine (`Ref/Loader.lean`)

Warps 14 and 15 run from `setmaxnreg` (pc 179) to `ret` (pc 9205), executing the persistent
scheduler, reading request metadata (`q0`, `q1`, `uk`), loading K/V blocks via page-table and
pointer `.local` spills and unrolled 16-row `cp.async` packets into the 3-slot ring, issuing
warp 14's 7 TMA groups for Q and Bias, and draining all ring slots. Uses
`PTX.V5.SiteMachine .deferred` with semantic register anchors extracted from `Decoded.kernel`
(zero `Lemmas/Flow` imports, zero `Cert` public imports, zero raw numeric register tuples, zero
`factsFrom`/`Ref.Live`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Loader
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (Scan)

noncomputable section

/-! ### Semantic register anchors extracted from `Decoded.kernel` -/

/-- First destination register of the instruction at `pc`. -/
@[expose] def dstRegAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .move m => match m.dsts with | some r :: _ => r | _ => 0
    | .int i => match i.dsts with | some r :: _ => r | _ => 0
    | .warp w => match w.dsts with | some r :: _ => r | _ => 0
    | .mem m => match m.dsts with | some r :: _ => r | _ => 0
    | .cvt c => c.d
    | .addr (.cvta _ _ _ d _) => d
    | .mbarWait p _ _ _ _ _ => p
    | _ => 0
  | none => 0

/-- Second destination register of a memory or warp instruction at `pc`. -/
@[expose] def dst1RegAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .mem m => (m.dsts[1]?).join.getD 0
    | .warp w => (w.dsts[1]?).join.getD 0
    | _ => 0
  | none => 0

/-- Destination shared-address register of a `cp.async` instruction at `pc`. -/
@[expose] def cpAsyncDstAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with | .cpAsync d _ _ _ _ _ _ => d | _ => 0
  | none => 0

/-- Source global-address register of a `cp.async` instruction at `pc`. -/
@[expose] def cpAsyncSrcAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with | .cpAsync _ _ s _ _ _ _ => s | _ => 0
  | none => 0

/-- Source-size register of a sized `cp.async` instruction at `pc`. -/
@[expose] def cpAsyncSzAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with | .cpAsync _ _ _ _ _ (.size (.reg r)) _ => r | _ => 0
  | none => 0

/-- Barrier address register of a `cp.async.mbarrier.arrive` instruction at `pc`. -/
@[expose] def cpAsyncArrAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with | .cpAsyncArrive _ r _ _ => r | _ => 0
  | none => 0

/-- Barrier address register of an `mbarrier.try_wait` or `mbarrier.arrive` at `pc`. -/
@[expose] def mbarAddrAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .mbarWait _ r _ _ _ _ => r
    | .mbarArrive r _ _ _ _ _ _ _ => r
    | _ => 0
  | none => 0

/-- Parity register of an `mbarrier.try_wait` at `pc`. -/
@[expose] def mbarParAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with | .mbarWait _ _ _ (.reg r) _ _ => r | _ => 0
  | none => 0

/-- Expected-bytes register of an `mbarrier.arrive.expect_tx` at `pc`. -/
@[expose] def mbarTxAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with | .mbarArrive _ _ (.reg r) _ _ _ _ _ => r | _ => 0
  | none => 0

/-- Tensor-map register of a `cp.async.bulk.tensor` at `pc`. -/
@[expose] def cpTensorMapAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with | .cpTensor _ _ _ _ (.reg r) _ _ _ _ _ _ => r | _ => 0
  | none => 0

/-- Cache-policy register of a `cp.async.bulk.tensor` at `pc`. -/
@[expose] def cpTensorPolAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with | .cpTensor _ _ _ _ _ _ _ _ _ _ (some (.reg r)) => r | _ => 0
  | none => 0

/-- Barrier register of a `cp.async.bulk.tensor` at `pc`. -/
@[expose] def cpTensorBarAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with | .cpTensor _ _ _ _ _ _ r _ _ _ _ => r | _ => 0
  | none => 0

/-- Coordinate register `i` of a `cp.async.bulk.tensor` at `pc`. -/
@[expose] def cpTensorCoordAt (pc i : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .cpTensor _ _ _ _ _ cs _ _ _ _ _ => match cs[i]? with | some (.reg r) => r | _ => 0
    | _ => 0
  | none => 0

/-- `idx`-th source register of an `int` or `move` or `warp` instruction at `pc`. -/
@[expose] def srcRegAt (pc idx : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .int i => match i.srcs[idx]? with | some (.reg r) => r | _ => 0
    | .move m => match m.srcs[idx]? with | some (.reg r) => r | _ => 0
    | .warp w => match w.srcs[idx]? with | some (.reg r) => r | _ => 0
    | _ => 0
  | none => 0

/-! ### Warp and word helpers -/

/-- The warp of the fragment: 15 for `true`, 14 for `false`. -/
@[expose] def wOf (b : Bool) : Nat := if b then 15 else 14

abbrev w32 (x : BitVec 64) : Value := .bits 32 x
abbrev w64 (x : BitVec 64) : Value := .bits 64 x
abbrev sbW (L : Launch) : BitVec 64 := BitVec.ofNat 64 L.sharedBase
abbrev tidW (L : Launch) (g : Nat) : BitVec 64 := BitVec.ofNat 64 (g % L.block)
abbrev warpW (w : Nat) : BitVec 64 := BitVec.ofNat 64 w
abbrev not14 (w : Nat) : Bool := scmpi .ne .b (warpW w) 14
abbrev nslot (s : BitVec 64) : BitVec 64 := sel (scmpi .eq .b (addi s 1) 3) (i32 0) (addi s 1)
abbrev npar (s q : BitVec 64) : BitVec 64 :=
  xor32 q (sel (scmpi .eq .b (addi s 1) 3) (i32 1) (i32 0))

/-! ### Self-contained persistent scheduler state & arithmetic -/

/-- Whether a scheduler scan belongs to the second pass. -/
@[expose] def scanLate : Scan → Bool
  | .second | .loop2 => true
  | _ => false

/-- The scheduler scan state (same fields as `Epilogue.D`, Flow-free). -/
structure SchedD where
  w : BitVec 64 := 0
  dn : BitVec 64 := 0
  tl : BitVec 64 := 0
  u1 : BitVec 64 := 0
  u2 : BitVec 64 := 0
  u4 : BitVec 64 := 0
  u8 : BitVec 64 := 0
  u16 : BitVec 64 := 0
  tot : BitVec 64 := 0
  grp : BitVec 64 := 0
  acc : BitVec 64 := 0
  gx : BitVec 64 := 0
  cur : BitVec 64 := 0
  bal : BitVec 64 := 0
  pv : BitVec 64 := 0
  nt : BitVec 64 := 0
  c0 : BitVec 64 := 0
  c1 : BitVec 64 := 0

abbrev laneW (L : Launch) (g : Nat) : BitVec 64 := truncBits 32 (BitVec.ofNat 64 (laneOf L g))
abbrev ctaW (L : Launch) (g : Nat) : BitVec 64 :=
  truncBits 32 (BitVec.ofNat 64 ((L.ctaidOf (g / L.block)).get .x))
abbrev paramW (n : Nat) : BitVec 64 := truncBits 32 (BitVec.ofNat 64 n)
abbrev headsW (p : Params) : BitVec 64 := paramW p.heads

@[expose] def batchOf (p : Params) (late : Bool) : BitVec 64 :=
  if late then paramW p.batch else BitVec.ofNat 64 p.batch

@[expose] def skipFirst (p : Params) (L : Launch) (g : Nat) : Bool :=
  !(scmpi .ne .b (laneW L g) 31 && scmp .lt .s (laneW L g) (BitVec.ofNat 64 p.batch))

abbrev reqOf (L : Launch) (g : Nat) (grp : BitVec 64) : BitVec 64 :=
  add32 (addi grp 31) (laneW L g)

@[expose] def skipLoop (p : Params) (L : Launch) (g : Nat) (late : Bool) (grp : BitVec 64) :
    Bool :=
  scmpi .eq .b (laneW L g) 31 || scmp .ge .s (reqOf L g grp) (batchOf p late)

@[expose] def tilesOf (dn w : BitVec 64) : BitVec 64 :=
  let r := sub32 dn w
  let s := add32 r (shru (shrs r 31) 24)
  add32 (shrs s 8) (sel (scmpi .gt .s r (-1) && scmp .ne .b r (andi s (-256))) (i32 1) (i32 0))

@[expose] def tlOf (p : Params) (L : Launch) (g : Nat) (k : Scan) (c : SchedD) (x : BitVec 64) :
    BitVec 64 :=
  match k with
  | .first | .second => sel (skipFirst p L g) (i32 0) (tilesOf x c.w)
  | .loop => sel (skipLoop p L g false c.grp) (i32 0) (tilesOf x c.w)
  | .loop2 => sel (skipLoop p L g true c.grp) (i32 0) (tilesOf x c.w)

abbrev ps1 (lane tl u : BitVec 64) : BitVec 64 := add32 (sel (scmpi .eq .b lane 0) (i32 0) u) tl
abbrev psk (lane s u : BitVec 64) (k : Int) : BitVec 64 :=
  add32 s (sel (scmpi .gt .u lane k) u (i32 0))

abbrev prefixOf (lane tl u1 u2 u4 u8 u16 : BitVec 64) : BitVec 64 :=
  psk lane (psk lane (psk lane (psk lane (ps1 lane tl u1) u2 1) u4 3) u8 7) u16 15

abbrev prefixD (L : Launch) (g : Nat) (c : SchedD) : BitVec 64 :=
  prefixOf (laneW L g) c.tl c.u1 c.u2 c.u4 c.u8 c.u16

abbrev chosen (c : SchedD) : BitVec 64 := add32 (popc c.bal) c.gx

@[expose] def loopOf (late : Bool) : Scan := if late then .loop2 else .loop

abbrev addrU (base : Nat) (i : BitVec 64) : Value :=
  .bits 64 (truncBits 64 (truncBits 64 (BitVec.ofNat 64 base) +
    truncBits 64 (BitVec.ofNat 64 ((r32 i).toNat * (i32 4).toNat))))

abbrev addrS (base : Nat) (i : BitVec 64) : Value :=
  .bits 64 (truncBits 64 (truncBits 64 (BitVec.ofNat 64 base) +
    truncBits 64 (truncBits (2 * 32)
      (BitVec.ofInt 64 (toSigned 32 (r32 i) * toSigned 32 (i32 4))))))

abbrev vbits : Value → BitVec 64
  | .bits _ x => x
  | _ => 0

/-! ### Site PCs -/

/-- The packet index (0..5) of a period's K (`v = false`) or V (`v = true`) half. -/
@[expose] def pk : Per → Bool → Nat
  | .prime, false => 0 | .prime, true => 1
  | .warm, false => 2 | .warm, true => 3
  | .steady, false => 4 | .steady, true => 5

@[expose] def lwPc (k : Nat) (h : Fin 2) : Nat :=
  ([[543, 609], [804, 854], [1003, 1072], [1238, 1292], [1469, 1537], [1632, 1685]].getD k [])
    |>.getD h.val 0

@[expose] def xlPc (k : Nat) (i : Fin 16) : Nat :=
  ([[544, 553, 561, 569, 577, 585, 593, 601, 610, 618, 626, 634, 642, 650, 658, 666],
    [805, 812, 818, 824, 830, 836, 842, 848, 855, 861, 867, 873, 879, 885, 891, 897],
    [1004, 1015, 1024, 1032, 1040, 1048, 1056, 1064, 1073, 1081, 1089, 1097, 1105, 1113, 1121,
      1129],
    [1239, 1249, 1256, 1262, 1268, 1274, 1280, 1286, 1293, 1299, 1305, 1311, 1317, 1323, 1329,
      1335],
    [1470, 1480, 1489, 1497, 1505, 1513, 1521, 1529, 1538, 1546, 1554, 1562, 1570, 1578, 1586,
      1594],
    [1633, 1642, 1649, 1655, 1661, 1667, 1673, 1679, 1686, 1692, 1698, 1704, 1710, 1716, 1722,
      1728]].getD k []).getD i.val 0

@[expose] def cpPc (k : Nat) (i : Fin 16) : Nat :=
  ([[550, 558, 566, 574, 582, 590, 598, 606, 615, 623, 631, 639, 647, 655, 663, 671],
    [810, 816, 822, 828, 834, 840, 846, 852, 859, 865, 871, 877, 883, 889, 895, 901],
    [1012, 1021, 1029, 1037, 1045, 1053, 1061, 1069, 1078, 1086, 1094, 1102, 1110, 1118, 1126,
      1134],
    [1247, 1254, 1260, 1266, 1272, 1278, 1284, 1290, 1297, 1303, 1309, 1315, 1321, 1327, 1333,
      1339],
    [1477, 1486, 1494, 1502, 1510, 1518, 1526, 1534, 1543, 1551, 1559, 1567, 1575, 1583, 1591,
      1599],
    [1640, 1647, 1653, 1659, 1665, 1671, 1677, 1683, 1690, 1696, 1702, 1708, 1714, 1720, 1726,
      1732]].getD k []).getD i.val 0

@[expose] def ptPPc (k : Nat) : Nat := [525, 790, 968, 1214, 1438, 1619].getD k 0
@[expose] def slotPc (k : Nat) : Nat := [517, 782, 960, 1206, 1430, 1611].getD k 0
@[expose] def commitPc (k : Nat) : Nat := [673, 903, 1136, 1341, 1601, 1734].getD k 0
@[expose] def arrivePc (k : Nat) : Nat := [674, 904, 1137, 1342, 1602, 1735].getD k 0
@[expose] def twPc (t : Fin 7) : Nat := [679, 704, 730, 756, 1146, 1175, 1361].getD t.val 0

@[expose] def tePc (t : Fin 7) (e : Fin 3) : Nat :=
  ([[682, 687, 694], [707, 712, 720], [733, 738, 746], [759, 765, 772], [1149, 1154, 1164],
    [1178, 1183, 1192], [1364, 1370, 1377]].getD t.val []).getD e.val 0

@[expose] def taPc (t : Fin 7) : Nat := [686, 711, 737, 763, 1153, 1182, 1368].getD t.val 0

@[expose] def tcPc (t : Fin 7) (c : Fin 2) : Nat :=
  ([[693, 700], [719, 727], [745, 753], [771, 779], [1163, 1173], [1191, 1200],
    [1376, 1383]].getD t.val []).getD c.val 0

@[expose] def Site.pc : Site → Nat
  | .setmax => 179
  | .word k => match k with | .first => 186 | .loop => 245 | .second => 1750 | .loop2 => 1805
  | .down k => match k with | .first => 187 | .loop => 247 | .second => 1751 | .loop2 => 1807
  | .up k j => match k with
    | .first => 206 + 4 * j.val | .loop => 268 + 3 * j.val
    | .second => 1771 + 3 * j.val | .loop2 => 1828 + 3 * j.val
  | .total k => match k with | .first => 226 | .loop => 283 | .second => 1786 | .loop2 => 1843
  | .vote l => if l then 1855 else 297
  | .pre l => if l then 1860 else 304
  | .tiles l => if l then 1861 else 308
  | .q0 => 381
  | .q1 => 382
  | .uk => 385
  | .pgLd per _ => match per with | .prime => 503 | .warm => 946 | .steady => 1416
  | .pgSt per _ => match per with | .prime => 506 | .warm => 949 | .steady => 1419
  | .rwSt per _ => match per with | .prime => 511 | .warm => 953 | .steady => 1423
  | .slot per v => slotPc (pk per v)
  | .ptP per v _ => ptPPc (pk per v)
  | .ptR per v _ => ptPPc (pk per v) + 2
  | .ptS per v _ => ptPPc (pk per v) + 9
  | .lw per v h => lwPc (pk per v) h
  | .xl per v i => xlPc (pk per v) i
  | .xh per v i => xlPc (pk per v) i + 1
  | .cp per v i c => cpPc (pk per v) i + c.val
  | .commit per v => commitPc (pk per v)
  | .arrive per v => arrivePc (pk per v)
  | .tw t => twPc t
  | .te t e => tePc t e
  | .ta t => taPc t
  | .tc t c => tcPc t c
  | .dw k => [1866, 1877, 1888].getD k.val 0
  | .dq => 1893
  | .de => 1896
  | .da => 1900
  | .exit => 9205

/-! ### Abstract state (`Coords`, `Setup`, `V`, `D`) -/

structure Coords where
  row : BitVec 64
  head : BitVec 64
  n1 : BitVec 64
  d1 : BitVec 64
  n2 : BitVec 64
  d2 : BitVec 64

structure Setup where
  r741 : BitVec 64
  r748 : BitVec 64
  p109 : Bool
  r751 : BitVec 64
  rd9 : BitVec 64
  rd11 : BitVec 64
  rd12 : BitVec 64
  rd13 : BitVec 64
  r755 : BitVec 64
  p112 : Bool
  r758 : BitVec 64
  r760 : BitVec 64
  r761 : BitVec 64
  r765 : BitVec 64
  p115 : Bool
  r28 : BitVec 64
  r769 : BitVec 64
  r773 : BitVec 64
  p118 : Bool
  r29 : BitVec 64
  p119 : Bool
  r31 : BitVec 64
  r32 : BitVec 64
  r778 : BitVec 64
  r35 : BitVec 64

structure V where
  sc : SchedD := {}
  ukw : BitVec 64 := 0
  pw : BitVec 64 := 0
  lp : BitVec 64 := 0
  lr : BitVec 64 := 0
  l0 : BitVec 64 := 0
  l1 : BitVec 64 := 0
  x0 : BitVec 64 := 0
  x1 : BitVec 64 := 0
  rnd : BitVec 64 := 0
  slot : BitVec 64 := 0
  par : BitVec 64 := 0
  bq0 : BitVec 64 := 0
  bq1 : BitVec 64 := 0
  qp : BitVec 64 := 0
  len : BitVec 64 := 0
  r56 : BitVec 64 := 0
  co : Coords := ⟨0, 0, 0, 0, 0, 0⟩
  su : Setup := ⟨0, 0, false, 0, 0, 0, 0, 0, 0, false, 0, 0, 0, 0, false, 0, 0, 0, false, 0, false,
    0, 0, 0, 0⟩

structure D where
  site : Site
  v : V
  k : Fin 2 := 0

abbrev D.mk' (s : Site) (v : V) : D := ⟨s, v, 0⟩
abbrev D.ite (c : Bool) (a b : D) : D := if c = true then a else b
abbrev D.iteS (c : Bool) (a b : D) : D :=
  ⟨if c = true then a.site else b.site, if c = true then a.v else b.v, 0⟩

/-! ### Arithmetic helpers for tile setup, page-table, pointer, and row packets -/

abbrev swz (x : BitVec 64) : BitVec 64 := xor32 (andi (shru x 3) 112) x
abbrev rowBase (L : Launch) (g : Nat) : BitVec 64 :=
  add32 (sbW L) (andi (shl (tidW L g) 4) 1008)
abbrev wideS (i : BitVec 64) : Value :=
  .bits 64 (truncBits (2 * 32) (BitVec.ofInt 64 (toSigned 32 (r32 i) * toSigned 32 (i32 4))))
abbrev emptyAt (L : Launch) (s : BitVec 64) : BitVec 64 := addi (add32 (sbW L) (shl s 3)) 56
abbrev wide4 (x : BitVec 64) : BitVec 64 := mulWide .s x 4
abbrev wideU4 (x : BitVec 64) : BitVec 64 := mulWide .u x 4
abbrev wideU2 (x : BitVec 64) : BitVec 64 := mulWide .u x 2
abbrev m64 (n : Int) : BitVec 64 := truncBits 64 (BitVec.ofInt 64 n)
abbrev lb (L : Launch) (o : Nat) : BitVec 64 := BitVec.ofNat 64 (L.localBase + o)
abbrev sx32 (y : BitVec 64) : BitVec 64 := truncBits 64 (BitVec.ofInt 64 (toSigned 32 y))
abbrev mad64 (x y z : BitVec 64) : BitVec 64 := truncBits 64 (r64 x * r64 y + r64 z)
abbrev and64 (x : BitVec 64) (n : Int) : BitVec 64 := r64 x &&& m64 n
abbrev tmap (i : Nat) : Value := .ptr 64 true (.param (param i)) 0
abbrev hiWord (x : BitVec 64) : BitVec 64 :=
  truncBits 32 (BitVec.ofNat 64 (x.toNat / 4294967296))
abbrev cdivS (x : BitVec 64) : BitVec 64 := shrs (add32 x (shru (shrs x 31) 25)) 7
abbrev cdivP (x : BitVec 64) : Bool :=
  scmpi .gt .s x (-1) && scmp .ne .b x (andi (add32 x (shru (shrs x 31) 25)) (-128))
abbrev rowsAt (L : Launch) (g : Nat) (c : BitVec 64) : BitVec 64 :=
  add32 (sbW L) (or32 (andi (shl (tidW L g) 4) 896) (shl c 1))
abbrev ptRow (p : Params) (v : V) : BitVec 64 :=
  add64 (BitVec.ofNat 64 p.pageTableBase)
    (shl64 (mul64 (BitVec.ofNat 64 p.pageTableStride) (sext (chosen v.sc))) 2)
abbrev warmRounds (v : V) : BitVec 64 := min32 (max32 v.su.r31 (i32 0)) (i32 9)
abbrev blocks (_p : Params) (_L : Launch) (_g : Nat) (v : V) : BitVec 64 := v.su.r28
abbrev startWarm (v : V) : BitVec 64 := sub32 v.r56 v.rnd
abbrev lenPrime (L : Launch) (g : Nat) (v : V) : BitVec 64 :=
  sel v.su.p119 (sub32 v.ukw (add32 (andi (shru (tidW L g) 3) 7) v.su.r32)) (i32 0)
abbrev lenWarm (L : Launch) (g : Nat) (v : V) : BitVec 64 :=
  sub32 v.ukw (or32 (andi (shru (tidW L g) 3) 7) (shl (startWarm v) 7))
abbrev lenSteady (L : Launch) (g : Nat) (v : V) : BitVec 64 :=
  sub32 v.ukw (add32 (andi (shru (tidW L g) 3) 7) (shl (startWarm v) 7))

@[expose] def coords (p : Params) (L : Launch) (g : Nat) (c : SchedD) : Coords :=
  let heads := headsW p
  let k := paramW 800
  let r19 := sub32 c.cur (mul32 c.tot heads)
  let r696 := sub32 (ctaW L g) (add32 r19 c.pv)
  let r697 := shl c.nt 8
  let r705 := sel (scmp .gt .s (shrs r697 3) k) (sel (scmp .gt .s (shrs r697 4) k)
    (sel (scmp .gt .s (shrs r697 5) k) (sel (scmp .gt .s (shrs r697 6) k) (i32 1) (i32 2))
      (i32 4)) (i32 8)) (i32 16)
  let r706 := min32 r705 heads
  let r707 := mul32 r706 c.nt
  let r712 := fdiv r696 r707
  let r714 := sub32 r696 (mul32 r712 r707)
  let r715 := mul32 r712 r706
  let r718 := sel (scmp .gt .s (add32 r715 r706) heads) (sub32 heads r715) r706
  let r723 := fdiv r714 r718
  ⟨add32 c.nt (not32 r723), sub32 (add32 r714 r715) (mul32 r723 r718), r696, r707, r714, r718⟩

@[expose] def setup (p : Params) (L : Launch) (g : Nat) (v : V) : Setup :=
  let c := v.sc
  let co := v.co
  let tid := tidW L g
  let r741 := shl co.row 8
  let r748 := add32 (mulhi co.head 715827883) (shru (mulhi co.head 715827883) 31)
  let p109 := scmpi .lt .s co.head 0 && scmp .ne .b co.head (mul32 r748 (i32 6))
  let r751 := add32 r748 (sel p109 (i32 (-1)) (i32 0))
  let rd9 := sext (chosen c)
  let rd235 := sext r751
  let r755 := cdivS v.ukw
  let p112 := cdivP v.ukw
  let r758 := add32 r755 (sel p112 (i32 1) (i32 0))
  let r760 := add32 (add32 r741 v.ukw) (sub32 c.c0 c.c1)
  let r761 := addi r760 256
  let r765 := cdivS r761
  let p115 := cdivP r761
  let r28 := min32 r758 (add32 r765 (sel p115 (i32 1) (i32 0)))
  let r769 := addi r760 128
  let r773 := cdivS r769
  let p118 := cdivP r769
  let r29 := sub32 (min32 r758 (add32 r773 (sel p118 (i32 1) (i32 0)))) r28
  let p119 := scmpi .gt .s r28 0
  let r31 := addi r28 (-1)
  let r32 := shl r31 7
  let r778 := sel p119 r32 (i32 0)
  { r741, r748, p109, r751, rd9
    rd11 := add64 (BitVec.ofNat 64 p.pageTableBase)
      (shl64 (mul64 (BitVec.ofNat 64 p.pageTableStride) rd9) 2)
    rd12 := add64 (BitVec.ofNat 64 p.kLayout.base)
      (shl64 (mul64 (BitVec.ofNat 64 p.kLayout.headStride) rd235) 1)
    rd13 := add64 (BitVec.ofNat 64 p.vLayout.base)
      (shl64 (mul64 (BitVec.ofNat 64 p.vLayout.headStride) rd235) 1)
    r755, p112, r758, r760, r761, r765, p115, r28, r769, r773, p118, r29, p119, r31, r32, r778
    r35 := or32 (add32 (andi (shru tid 3) 7) (andi (shl tid 3) 56)) r778 }

@[expose]
def row0 (_p : Params) (L : Launch) (g : Nat) (v : V) (per : Per) (it : Fin 2) : BitVec 64 :=
  let tid := tidW L g
  match per with
  | .prime => add32 v.su.r35 (shl (i32 it.val) 6)
  | .warm =>
    add32 (add32 (or32 (andi (shru tid 3) 7) (andi (shl tid 3) 56))
      (shl (sub32 v.r56 v.rnd) 7)) (shl (i32 it.val) 6)
  | .steady =>
    add32 (or32 (or32 (andi (shru tid 3) 7) (andi (shl tid 3) 56))
      (shl (sub32 v.r56 v.rnd) 7)) (shl (i32 it.val) 6)

@[expose] def pgIdx (r36 : BitVec 64) : BitVec 64 :=
  let hi := hiWord (mul64 (BitVec.ofNat 64 1) (zext r36))
  shrur (add32 (shrur (sub32 r36 hi) (i32 1)) hi) (i32 3)

/-! ### Transitions (`succ`) -/

@[expose] def word32 (v : Value) (f : BitVec 64 → D) : Option (Option D) :=
  match v with
  | .bits 32 x => some (some (f x))
  | _ => some none

abbrev scAt (d : D) (s : Site) (f : SchedD → SchedD) : D :=
  D.mk' s { d.v with sc := f d.v.sc }

abbrev drain0 (v : V) : V := { v with slot := i32 0, par := i32 1, qp := i32 1 }

@[expose] def scanExit (p : Params) (late : Bool) (d : D) (gx cur : BitVec 64) : D :=
  let v := if late then { d.v with qp := i32 0 } else d.v
  D.ite (scmp .ge .s gx (batchOf p late))
    (D.mk' (.dw 0) (if late then v else drain0 v))
    (D.mk' (.vote late) { v with sc := { v.sc with gx := gx, cur := cur } })

@[expose]
def loopHead (p : Params) (L : Launch) (g : Nat) (late : Bool) (d : D) (grp acc : BitVec 64) :
    D :=
  D.ite (scmp .ge .s (addi grp 31) (batchOf p late))
    (scanExit p late d (min32 (addi grp 31) (batchOf p late)) (addi (ctaW L g) 1))
    (D.ite (scmp .gt .s (reqOf L g grp) (batchOf p late))
      (scAt d (.down (loopOf late)) fun c => { c with grp := grp, acc := acc, w := i32 0 })
      (scAt d (.word (loopOf late)) fun c => { c with grp := grp, acc := acc }))

@[expose]
def afterTotal (p : Params) (L : Launch) (g : Nat) (k : Scan) (d : D) (x : BitVec 64) : D :=
  let d := scAt d d.site fun c => { c with tot := x }
  match k with
  | .first | .second =>
    D.ite (scmp .gt .s (mul32 x (headsW p)) (ctaW L g))
      (scanExit p (scanLate k) d (i32 0) (mul32 x (headsW p)))
      (loopHead p L g (scanLate k) d (i32 0) (mul32 x (headsW p)))
  | .loop | .loop2 =>
    D.ite (scmp .le .s (mad32 x (headsW p) d.v.sc.acc) (ctaW L g))
      (loopHead p L g (scanLate k) d (min32 (addi d.v.sc.grp 31) (batchOf p (scanLate k)))
        (mad32 x (headsW p) d.v.sc.acc))
      (scanExit p (scanLate k) d (min32 (addi d.v.sc.grp 31) (batchOf p (scanLate k)))
        (mad32 x (headsW p) d.v.sc.acc))

@[expose] def afterTiles (p : Params) (L : Launch) (g : Nat) (d : D) (x : BitVec 64) : Option D :=
  let d := scAt d d.site fun c => { c with nt := x }
  let co := coords p L g d.v.sc
  let v := drain0 { d.v with co := co }
  if divOk co.n1 co.d1 then
    if divOk co.n2 co.d2 then
      some (D.ite (scmp .lt .s (chosen d.v.sc) (paramW p.batch)) (D.mk' .q0 v) (D.mk' (.dw 0) v))
    else none
  else none

@[expose] def passStart (p : Params) (L : Launch) (g : Nat) (late : Bool) (d : D) : D :=
  let k : Scan := if late then .second else .first
  D.ite (scmp .gt .s (laneW L g) (if late then paramW p.batch else BitVec.ofNat 64 p.batch))
    (scAt d (.down k) fun c => { c with w := i32 0 }) (D.mk' (.word k) d.v)

abbrev withSetup (p : Params) (L : Launch) (g : Nat) (v : V) : V := { v with su := setup p L g v }

@[expose, irreducible] def geW (x y : BitVec 64) : Bool := scmp .ge .s x y
@[expose, irreducible] def ltZ (x : BitVec 64) : Bool := scmpi .lt .s x 0

theorem geW_eq (x y : BitVec 64) : geW x y = scmp .ge .s x y := by delta geW; rfl
theorem ltZ_eq (x : BitVec 64) : ltZ x = scmpi .lt .s x 0 := by delta ltZ; rfl

@[expose] def rowCond (p : Params) (L : Launch) (g : Nat) (v : V) (per : Per) (it : Fin 2) :
    Bool :=
  if per = .prime then scmp .ge .s (row0 p L g v per it) v.ukw
  else geW (row0 p L g v per it) v.ukw

@[expose] def pgEnter (p : Params) (L : Launch) (g : Nat) (d : D) (per : Per) (it : Fin 2) : D :=
  D.iteS (rowCond p L g d.v per it)
    (D.mk' (.pgSt per it) { d.v with pw := i32 0 }) (D.mk' (.pgLd per it) d.v)

@[expose] def afterTail (p : Params) (L : Launch) (g : Nat) (d : D) : D :=
  let v := { d.v with rnd := warmRounds d.v }
  D.iteS (scmp .ge .s (warmRounds d.v) d.v.su.r31)
    (passStart p L g true (D.mk' d.site v)) (pgEnter p L g (D.mk' d.site v) .steady 0)

@[expose] def afterWarm (p : Params) (L : Launch) (g w : Nat) (d : D) : D :=
  let r28 := blocks p L g d.v
  let r29 := d.v.su.r29
  D.iteS (not14 w || !(scmpi .gt .s r28 10 && scmpi .lt .s r29 0)) (afterTail p L g d)
    (D.mk' (.tw 6) d.v)

@[expose] def afterPrime (p : Params) (L : Launch) (g w : Nat) (d : D) : D :=
  let v := { d.v with slot := i32 2, par := i32 1, r56 := addi (blocks p L g d.v) (-2) }
  D.iteS (scmpi .lt .s (blocks p L g d.v) 2) (afterWarm p L g w (D.mk' d.site v))
    (pgEnter p L g (D.mk' d.site { v with rnd := i32 0, bq1 := d.v.bq0 }) .warm 0)

abbrev roundV (v : V) : V :=
  { v with
    slot := nslot (nslot v.slot)
    par := npar (nslot v.slot) (npar v.slot v.par)
    rnd := addi v.rnd 1 }

@[expose] def warmEnd (p : Params) (L : Launch) (g w : Nat) (d : D) : D :=
  D.iteS (scmp .ne .b (addi d.v.rnd 1) (warmRounds d.v))
    (pgEnter p L g (D.mk' d.site (roundV d.v)) .warm 0)
    (afterWarm p L g w (D.mk' d.site (roundV d.v)))

@[expose] def steadyEnd (p : Params) (L : Launch) (g : Nat) (d : D) : D :=
  D.iteS (scmp .lt .s (addi d.v.rnd 1) d.v.su.r31)
    (pgEnter p L g (D.mk' d.site (roundV d.v)) .steady 0)
    (passStart p L g true (D.mk' d.site (roundV d.v)))

@[expose] def afterArrive (p : Params) (L : Launch) (g w : Nat) (d : D) : Per → Bool → D
  | .prime, false =>
    D.ite (not14 w) (D.mk' (.slot .prime true) { d.v with bq0 := i32 1 })
      (D.mk' (.tw 0) { d.v with bq0 := i32 1 })
  | .prime, true => afterPrime p L g w d
  | .warm, false => D.ite (not14 w) (D.mk' (.slot .warm true) d.v) (D.mk' (.tw 4) d.v)
  | .warm, true => warmEnd p L g w d
  | .steady, false => D.mk' (.slot .steady true) d.v
  | .steady, true => steadyEnd p L g d

@[expose] def groupEnd (p : Params) (L : Launch) (g : Nat) (d : D) : Fin 7 → D
  | 0 => D.mk' (.tw 1) d.v
  | 1 => D.mk' (.tw 2) d.v
  | 2 => D.mk' (.tw 3) d.v
  | 3 => D.mk' (.slot .prime true) d.v
  | 4 => D.mk' (.tw 5) d.v
  | 5 => D.mk' (.slot .warm true) { d.v with bq0 := xori d.v.bq0 1, bq1 := xori d.v.bq1 1 }
  | 6 => afterTail p L g d
where xori (x : BitVec 64) (n : Int) : BitVec 64 := r32 x ^^^ i32 n

@[expose] def teNext (p : Params) (L : Launch) (g : Nat) (d : D) (t : Fin 7) : Fin 3 → D
  | 0 => D.mk' (.te t 1) d.v
  | 1 => D.mk' (.te t 2) d.v
  | 2 => groupEnd p L g (if t.val = 3 then { d with v := { d.v with bq0 := i32 0 } } else d) t

@[expose] def teElected (d : D) (t : Fin 7) : Fin 3 → D
  | 0 => D.mk' (.ta t) d.v
  | 1 => D.mk' (.tc t 0) d.v
  | 2 => D.mk' (.tc t 1) (if t.val = 3 then { d.v with bq0 := i32 0 } else d.v)

@[expose] def dwNext (w : Nat) (d : D) : Fin 3 → D
  | 0 => D.mk' (.dw 1) d.v
  | 1 => D.mk' (.dw 2) d.v
  | 2 => D.ite (not14 w) (D.mk' .exit d.v) (D.mk' .dq d.v)

/-- Entry into the shared exit tail (pcs 1901..9205), which only reaches `ret` for the loader
warps 14 and 15; any other warp leaves the loader machine. -/
@[expose] def toExit (w : Nat) (d : D) : Option (Option D) :=
  if w = 14 ∨ w = 15 then some (some (D.mk' .exit d.v)) else some none

@[expose] def pkStart (L : Launch) (g : Nat) (d : D) (per : Per) (b : Bool) : D :=
  if per = .prime then D.mk' (.lw per b 0) d.v
  else if b = true then D.mk' (.lw per b 0) d.v
  else D.mk' (.lw per b 0) { d.v with
    len := sel (scmpi .lt .s (startWarm d.v) 0) (i32 0)
      (if per = .warm then lenWarm L g d.v else lenSteady L g d.v) }

@[expose] def succ (p : Params) (L : Launch) (g w : Nat) (d : D) (e : Event) :
    Option (Option D) :=
  let go (s : Site) : Option (Option D) := some (some (D.mk' s d.v))
  match d.site with
  | .setmax => some (some (passStart p L g false d))
  | .word k =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => word32 v fun x => scAt d (.down k) fun c => { c with w := x }
      | .error _ => none
    | _ => none
  | .down k =>
    match e.kind with
    | .shfl _ _ _ _ v _ => word32 v fun x =>
      scAt d (.up k 0) fun c => { c with dn := x, tl := tlOf p L g k c x }
    | _ => none
  | .up k j =>
    match e.kind with
    | .shfl _ _ _ _ v _ => word32 v fun x =>
      match j with
      | 0 => scAt d (.up k 1) fun c => { c with u1 := x }
      | 1 => scAt d (.up k 2) fun c => { c with u2 := x }
      | 2 => scAt d (.up k 3) fun c => { c with u4 := x }
      | 3 => scAt d (.up k 4) fun c => { c with u8 := x }
      | 4 => scAt d (.total k) fun c => { c with u16 := x }
    | _ => none
  | .total k =>
    match e.kind with
    | .shfl _ _ _ _ v _ => word32 v (afterTotal p L g k d)
    | _ => none
  | .vote late =>
    match e.kind with
    | .vote _ _ b =>
      let d := scAt d d.site fun c => { c with bal := BitVec.ofNat 64 b.toNat }
      some (some (D.ite (scmpi .eq .b d.v.sc.bal 0)
        (scAt d (.tiles late) fun c => { c with pv := i32 0 }) (D.mk' (.pre late) d.v)))
    | _ => none
  | .pre late =>
    match e.kind with
    | .shfl _ _ _ _ v _ => word32 v fun x =>
      if late then scAt d (.tiles true) fun c => c
      else scAt d (.tiles false) fun c => { c with pv := mul32 x (headsW p) }
    | _ => none
  | .tiles late =>
    match e.kind with
    | .shfl _ _ _ _ v _ =>
      match v with
      | .bits 32 x =>
        if late then some (some (scAt d (.dw 0) fun c => c))
        else (afterTiles p L g d x).map some
      | _ => some none
    | _ => none
  | .q0 =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => word32 v fun x => scAt d .q1 fun c => { c with c0 := x }
      | .error _ => none
    | _ => none
  | .q1 =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => word32 v fun x => scAt d .uk fun c => { c with c1 := x }
      | .error _ => none
    | _ => none
  | .uk =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => word32 v fun x =>
        pgEnter p L g (D.mk' .uk (withSetup p L g { d.v with ukw := x })) .prime 0
      | .error _ => none
    | _ => none
  | .pgLd per it =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => word32 v fun x => D.mk' (.pgSt per it) { d.v with pw := x }
      | .error _ => none
    | _ => none
  | .pgSt per it => go (.rwSt per it)
  | .rwSt per it =>
    if it.val = 0 then some (some (pgEnter p L g d per 1)) else go (.slot per false)
  | .slot per v =>
    match e.kind with
    | .wait _ _ ok _ _ => some (some (if ok then D.mk' (.ptP per v 0) d.v else d))
    | _ => none
  | .ptP per v it =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok x => word32 x fun y => D.mk' (.ptR per v it) { d.v with lp := y }
      | .error _ => none
    | _ => none
  | .ptR per v it =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok x => word32 x fun y => D.mk' (.ptS per v it) { d.v with lr := y }
      | .error _ => none
    | _ => none
  | .ptS per v it => if it.val = 0 then go (.ptP per v 1) else some (some (pkStart L g d per v))
  | .lw per v h =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok x => word32 x fun y =>
        if d.k.val = 0 then ⟨.lw per v h, { d.v with l0 := y }, 1⟩
        else D.mk' (.xl per v ⟨8 * h.val, by omega⟩) { d.v with l1 := y }
      | .error _ => none
    | _ => none
  | .xl per v i =>
    match e.kind with
    | .shfl _ _ _ _ x _ => word32 x fun y => D.mk' (.xh per v i) { d.v with x0 := y }
    | _ => none
  | .xh per v i =>
    match e.kind with
    | .shfl _ _ _ _ x _ => word32 x fun y => D.mk' (.cp per v i 0) { d.v with x1 := y }
    | _ => none
  | .cp per v i c =>
    if c.val = 0 then go (.cp per v i 1)
    else if i.val = 7 then go (.lw per v 1)
    else if i.val = 15 then go (.commit per v) else go (.xl per v (i + 1))
  | .commit per v => go (.arrive per v)
  | .arrive per v => some (some (afterArrive p L g w d per v))
  | .tw t =>
    match e.kind with
    | .wait _ _ ok _ _ => some (some (if ok then D.mk' (.te t 0) d.v else d))
    | _ => none
  | .te t i =>
    match e.kind with
    | .elect _ _ ld =>
      some (some (if laneOf L g = ld then teElected d t i else teNext p L g d t i))
    | _ => none
  | .ta t => go (.te t 1)
  | .tc t c => if c.val = 0 then go (.te t 2) else some (some (groupEnd p L g d t))
  | .dw k =>
    match e.kind with
    | .wait _ _ ok _ _ =>
      if ok = true ∧ k.val = 2 ∧ not14 w = true then toExit w d
      else some (some (if ok then dwNext w d k else d))
    | _ => none
  | .dq =>
    match e.kind with
    | .wait _ _ ok _ _ => some (some (if ok then D.mk' .de d.v else d))
    | _ => none
  | .de =>
    match e.kind with
    | .elect _ _ ld => if laneOf L g = ld then some (some (D.mk' .da d.v)) else toExit w d
    | _ => none
  | .da => toExit w d
  | .exit => none

@[expose] def Site.midOk : Site → Fin 2 → Prop
  | .lw _ _ _, _ => True
  | _, _ => False

@[expose] def accOf : Fin 2 → BitVec 64 → List Value
  | ⟨0, _⟩, _ => []
  | ⟨_ + 1, _⟩, l0 => [.bits 32 l0]

/-! ### Semantic register predicates (`AtD`) -/

/-- The 25 launch/ABI registers immutable throughout the loader lifetime. -/
@[expose] def StartRegs (p : Params) (L : Launch) (g w : Nat) (t : TState) : Prop :=
  t.regs (dstRegAt 26) = some (b32 (g % L.block)) ∧
  t.regs (dstRegAt 35) = some (b32 w) ∧
  t.regs (dstRegAt 174) = some (w32 (ctaW L g)) ∧
  t.regs (dstRegAt 4) = some (b32 16) ∧
  t.regs (dstRegAt 25) = some (b32 L.sharedBase) ∧
  t.regs (dstRegAt 18) = some (.ptr 64 false (.param (param 11)) 0) ∧
  t.regs (dstRegAt 17) = some (.ptr 64 false (.param (param 10)) 0) ∧
  t.regs (dstRegAt 16) = some (.ptr 64 false (.param (param 9)) 0) ∧
  t.regs (dstRegAt 20) = some (b64 (L.localBase + 0)) ∧
  t.regs (dstRegAt 21) = some (b64 (L.localBase + 32)) ∧
  t.regs (dstRegAt 22) = some (b64 (L.localBase + 64)) ∧
  t.regs (dstRegAt 23) = some (b64 (L.localBase + 96)) ∧
  t.regs (dstRegAt 5) = some (b64 p.kLayout.base) ∧
  t.regs (dstRegAt 3) = some (b64 p.kLayout.rowStride) ∧
  t.regs (dstRegAt 2) = some (b64 p.kLayout.headStride) ∧
  t.regs (dstRegAt 1) = some (b64 p.kLayout.pageStride) ∧
  t.regs (dstRegAt 9) = some (b64 p.vLayout.base) ∧
  t.regs (dstRegAt 8) = some (b64 p.vLayout.rowStride) ∧
  t.regs (dstRegAt 7) = some (b64 p.vLayout.headStride) ∧
  t.regs (dstRegAt 6) = some (b64 p.vLayout.pageStride) ∧
  t.regs (dstRegAt 12) = some (b64 p.cuQBase) ∧
  t.regs (dstRegAt 13) = some (b64 p.usedKBase) ∧
  t.regs (dstRegAt 15) = some (b64 p.pageTableBase) ∧
  t.regs (dstRegAt 14) = some (b64 p.pageTableStride) ∧
  t.regs (dstRegAt 19) = some (b64 p.cuQBase)

/-- Ring slot and parity registers, live from the first block through the drain. -/
@[expose] def RingRegs (v : V) (t : TState) : Prop :=
  t.regs (dstRegAt 371) = some (w32 v.slot) ∧
  t.regs (dstRegAt 374) = some (w32 v.par)

/-- The 22 live tile-setup registers, immutable from pc 488 through pc 1906, plus the lane id
and the first-scan skip predicate that the second scheduler pass reuses. -/
@[expose] def SetupRegs (p : Params) (L : Launch) (g : Nat) (v : V) (t : TState) : Prop :=
  let c := v.sc
  let su := v.su
  t.regs (dstRegAt 387) = some (w32 (add32 c.c0 su.r741)) ∧
  t.regs (dstRegAt 385) = some (w32 v.ukw) ∧
  t.regs (dstRegAt 291) = some (w32 v.co.head) ∧
  t.regs (dstRegAt 178) = some (w32 (chosen c)) ∧
  t.regs (dstRegAt 355) = some (b64 16) ∧
  t.regs (dstRegAt 425) = some (w64 su.rd11) ∧
  t.regs (dstRegAt 435) = some (w64 su.rd12) ∧
  t.regs (dstRegAt 438) = some (w64 su.rd13) ∧
  t.regs (dstRegAt 462) = some (w32 su.r28) ∧
  t.regs (dstRegAt 475) = some (w32 su.r29) ∧
  t.regs (dstRegAt 476) = some (w32 (max32 su.r29 (i32 0))) ∧
  t.regs (dstRegAt 477) = some (.pred su.p119) ∧
  t.regs (dstRegAt 478) = some (w32 su.r31) ∧
  t.regs (dstRegAt 479) = some (w32 su.r32) ∧
  t.regs (dstRegAt 481) = some (w32 (i32 1)) ∧
  t.regs (dstRegAt 482) = some (w32 (i32 3)) ∧
  t.regs (dstRegAt 484) = some (w32 su.r35) ∧
  t.regs (dstRegAt 485) = some (b64 1) ∧
  t.regs (dstRegAt 357) = some (w32 (andi (shru (tidW L g) 3) 7)) ∧
  t.regs (dstRegAt 359) = some (w32 (andi (shl (tidW L g) 3) 56)) ∧
  t.regs (dstRegAt 366) = some (w32 (swz (addi (rowBase L g) 68608))) ∧
  t.regs (dstRegAt 370) = some (w32 (swz (addi (rowBase L g) 69632))) ∧
  t.regs (dstRegAt 180) = some (w32 (laneW L g)) ∧
  t.regs (dstRegAt 193) = some (.pred (skipFirst p L g))

/-- Registers live across the warm loop. -/
@[expose] def WarmRegs (L : Launch) (g w : Nat) (v : V) (t : TState) : Prop :=
  let su := v.su
  t.regs (dstRegAt 913) = some (w32 v.rnd) ∧
  t.regs (dstRegAt 675) = some (w32 v.bq0) ∧
  t.regs (dstRegAt 916) = some (w32 v.bq1) ∧
  RingRegs v t ∧
  t.regs (dstRegAt 907) = some (w32 v.r56) ∧
  t.regs (dstRegAt 912) = some (w32 (shru su.r29 31)) ∧
  t.regs (dstRegAt 906) = some (.pred (scmpi .gt .s su.r28 10 && scmpi .lt .s su.r29 0)) ∧
  t.regs (dstRegAt 538) = some (.pred (not14 w)) ∧
  t.regs (dstRegAt 926) = some (w32 (andi (shl (tidW L g) 3) 56))

/-- Registers live across the steady loop. -/
@[expose] def SteadyRegs (p : Params) (L : Launch) (g : Nat) (v : V) (t : TState) : Prop :=
  let r84 := sub32 v.r56 v.rnd
  let r86 := andi (shru (tidW L g) 3) 7
  let r87 := andi (shl (tidW L g) 3) 56
  t.regs (dstRegAt 1354) = some (w32 v.rnd) ∧
  RingRegs v t ∧
  t.regs (dstRegAt 907) = some (w32 v.r56) ∧
  t.regs (dstRegAt 1396) = some (w32 r84) ∧
  t.regs (dstRegAt 1397) = some (w32 (shl r84 7)) ∧
  t.regs (dstRegAt 1387) = some (w32 r86) ∧
  t.regs (dstRegAt 1389) = some (w32 r87) ∧
  t.regs (dstRegAt 1390) = some (w32 (or32 r86 r87)) ∧
  t.regs (dstRegAt 1394) = some (w64 (ptRow p v)) ∧
  t.regs (dstRegAt 1395) = some (w64 (wideU2 r87))

/-- Steady row bases, computed after the steady K pointer loop and live through the V half. -/
@[expose] def SteadyRowRegs (L : Launch) (g : Nat) (t : TState) : Prop :=
  let r1086 := rowsAt L g (andi (shl (tidW L g) 3) 56)
  t.regs (dstRegAt 1459) = some (w32 (swz (addi r1086 69632))) ∧
  t.regs (dstRegAt 1463) = some (w32 (swz (addi r1086 68608)))

/-- Computed `cp.async` source sizes for rows `0 .. lim - 1` of packet `k`. -/
@[expose] def SzReady (k : Nat) (len : BitVec 64) (lim : Nat) (t : TState) : Prop :=
  ∀ j : Fin 16, j.val < lim →
    t.regs (cpAsyncSzAt (cpPc k j)) =
      some (w32 (sel (scmpi .gt .s len (8 * j.val)) (i32 16) (i32 0)))

/-- Pointer-loop registers for packet `k`, iteration `it`, at `ptP`, `ptR`, or `ptS`. -/
@[expose] def PtRegsAt (p : Params) (L : Launch) (v : V) (k : Nat) (it : Fin 2)
    (stage : Fin 3) (t : TState) : Prop :=
  let b := ptPPc k
  let itv := m64 it.val
  let a := shl64 itv 2
  let lay := if k % 2 = 0 then p.kLayout else p.vLayout
  let base := if k % 2 = 0 then v.su.rd12 else v.su.rd13
  let dst := if k = 2 ∨ k = 4 then lb L 32 else lb L 0
  t.regs (dstRegAt (b - 5)) = some (w64 itv) ∧
  t.regs (dstRegAt (b - 3)) = some (.pred (it.val = 0)) ∧
  t.regs (dstRegAt (b - 2)) = some (w64 a) ∧
  t.regs (dstRegAt (b - 1)) = some (w64 (add64 (lb L 96) a)) ∧
  (stage.val ≥ 1 →
    t.regs (dstRegAt b) = some (w64 (sx32 v.lp)) ∧
    t.regs (dstRegAt (b + 1)) = some (w64 (add64 (lb L 64) a))) ∧
  (stage.val ≥ 2 →
    t.regs (dstRegAt (b + 2)) = some (w64 (sx32 v.lr)) ∧
    t.regs (dstRegAt (b + 6)) = some (w64 (add64 base (shl64
      (mad64 (BitVec.ofNat 64 lay.rowStride) (sx32 v.lr)
        (mul64 (BitVec.ofNat 64 lay.pageStride) (sx32 v.lp))) 1))) ∧
    t.regs (dstRegAt (b + 8)) = some (w64 (add64 dst (shl64 itv 3))))

/-- Page-table loop registers for period `per`, iteration `it`, at `pgLd`, `pgSt`, or `rwSt`. -/
@[expose] def PgRegsAt (p : Params) (L : Launch) (g : Nat) (v : V) (per : Per) (it : Fin 2)
    (stage : Fin 3) (t : TState) : Prop :=
  let r0 := row0 p L g v per it
  let r1 := pgIdx r0
  match per with
  | .prime =>
    t.regs (dstRegAt 486) = some (w32 (i32 it.val)) ∧
    t.regs (dstRegAt 488) = some (.pred (it.val = 0)) ∧
    t.regs (dstRegAt 490) = some (w32 r0) ∧
    t.regs (dstRegAt 497) = some (w32 r1) ∧
    (stage.val = 0 → t.regs (dstRegAt 502) = some (w64 (add64 v.su.rd11 (wide4 r1)))) ∧
    (stage.val ≥ 1 →
      t.regs (dstRegAt 499) = some (w32 v.pw) ∧
      t.regs (dstRegAt 504) = some (w64 (wideU4 (i32 it.val))) ∧
      t.regs (dstRegAt 505) = some (w64 (add64 (lb L 96) (wideU4 (i32 it.val))))) ∧
    (stage.val ≥ 2 →
      t.regs (dstRegAt 507) = some (w64 (add64 (lb L 64) (wideU4 (i32 it.val)))) ∧
      t.regs (dstRegAt 510) = some (w32 (sub32 r0 (mul32 r1 (i32 16)))))
  | .warm =>
    t.regs (dstRegAt 921) = some (.pred (it.val = 0)) ∧
    t.regs (dstRegAt 919) = some (w32 (i32 it.val)) ∧
    t.regs (dstRegAt 918) = some (w32 (shl (sub32 v.r56 v.rnd) 7)) ∧
    t.regs (dstRegAt 929) = some (w32 r0) ∧
    t.regs (dstRegAt 936) = some (w32 r1) ∧
    (stage.val = 0 → t.regs (dstRegAt 945) = some (w64 (add64 (ptRow p v) (wide4 r1)))) ∧
    (stage.val ≥ 1 →
      t.regs (dstRegAt 938) = some (w32 v.pw) ∧
      t.regs (dstRegAt 947) = some (w64 (wideU4 (i32 it.val))) ∧
      t.regs (dstRegAt 948) = some (w64 (add64 (lb L 96) (wideU4 (i32 it.val))))) ∧
    (stage.val ≥ 2 →
      t.regs (dstRegAt 950) = some (w64 (add64 (lb L 64) (wideU4 (i32 it.val)))) ∧
      t.regs (dstRegAt 952) = some (w32 (sub32 r0 (mul32 r1 (BitVec.ofNat 64 16)))))
  | .steady =>
    let r84 := sub32 v.r56 v.rnd
    let r1070 := or32 (andi (shru (tidW L g) 3) 7) (andi (shl (tidW L g) 3) 56)
    t.regs (dstRegAt 1401) = some (.pred (it.val = 0)) ∧
    t.regs (dstRegAt 1399) = some (w32 (i32 it.val)) ∧
    t.regs (dstRegAt 1398) = some (w32 (or32 r1070 (shl r84 7))) ∧
    t.regs (dstRegAt 1403) = some (w32 r0) ∧
    t.regs (dstRegAt 1410) = some (w32 r1) ∧
    (stage.val = 0 → t.regs (dstRegAt 1415) = some (w64 (add64 (ptRow p v) (wide4 r1)))) ∧
    (stage.val ≥ 1 →
      t.regs (dstRegAt 1412) = some (w32 v.pw) ∧
      t.regs (dstRegAt 1417) = some (w64 (wideU4 (i32 it.val))) ∧
      t.regs (dstRegAt 1418) = some (w64 (add64 (lb L 96) (wideU4 (i32 it.val))))) ∧
    (stage.val ≥ 2 →
      t.regs (dstRegAt 1420) = some (w64 (add64 (lb L 64) (wideU4 (i32 it.val)))) ∧
      t.regs (dstRegAt 1422) = some (w32 (sub32 r0 (mul32 r1 (BitVec.ofNat 64 16)))))

/-- Scheduler scan registers for scan `k`. -/
@[expose] def ScanRegs (p : Params) (L : Launch) (g : Nat) (c : SchedD) (k : Scan)
    (t : TState) : Prop :=
  let lane := laneW L g
  t.regs (dstRegAt 180) = some (w32 lane) ∧
  match k with
  | .first =>
    t.regs (dstRegAt 178) = some (b32 p.batch)
  | .loop =>
    t.regs (dstRegAt 178) = some (b32 p.batch) ∧
    t.regs (dstRegAt 205) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 231) = some (w32 (addi (ctaW L g) 1)) ∧
    t.regs (dstRegAt 239) = some (w32 (reqOf L g c.grp)) ∧
    t.regs (dstRegAt 233) = some (w32 c.acc) ∧
    t.regs (dstRegAt 229) = some (w32 (min32 (addi c.grp 31) (batchOf p false))) ∧
    t.regs (dstRegAt 193) = some (.pred (skipFirst p L g))
  | .second =>
    t.regs (dstRegAt 1744) = some (w32 (paramW p.batch)) ∧
    t.regs (dstRegAt 193) = some (.pred (skipFirst p L g))
  | .loop2 =>
    t.regs (dstRegAt 1744) = some (w32 (paramW p.batch)) ∧
    t.regs (dstRegAt 1765) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 1791) = some (w32 (addi (ctaW L g) 1)) ∧
    t.regs (dstRegAt 1799) = some (w32 (reqOf L g c.grp)) ∧
    t.regs (dstRegAt 1793) = some (w32 c.acc) ∧
    t.regs (dstRegAt 1789) = some (w32 (min32 (addi c.grp 31) (batchOf p true)))

/-- The global address register feeding the scan's `word` load (computed only on the
fall-through into `word`, not on the branch to `down`). -/
@[expose] def WordAddrRegs (p : Params) (L : Launch) (g : Nat) (c : SchedD) (k : Scan)
    (t : TState) : Prop :=
  match k with
  | .first => t.regs (dstRegAt 185) = some (addrU p.cuQBase (laneW L g))
  | .loop => t.regs (dstRegAt 244) = some (addrS p.cuQBase (reqOf L g c.grp))
  | .second => t.regs (dstRegAt 1749) = some (addrU p.cuQBase (laneW L g))
  | .loop2 => t.regs (dstRegAt 1804) = some (addrS p.cuQBase (reqOf L g c.grp))

/-- Partial-sum registers at `.up k j` and `.total k`. -/
@[expose] def UpRegs (p : Params) (L : Launch) (g : Nat) (c : SchedD) (k : Scan) (step : Nat)
    (t : TState) : Prop :=
  let lane := laneW L g
  let s1 := ps1 lane c.tl c.u1
  let s2 := psk lane s1 c.u2 1
  let s3 := psk lane s2 c.u4 3
  let s4 := psk lane s3 c.u8 7
  let pref := psk lane s4 c.u16 15
  let val := match step with
    | 0 => c.tl | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | _ => pref
  match k with
  | .first =>
    t.regs (dstRegAt 205) = some (w32 (headsW p)) ∧
    t.regs (match step with
      | 0 => dstRegAt 192 | 1 => dstRegAt 209 | 2 => dstRegAt 213 | 3 => dstRegAt 217
      | 4 => dstRegAt 221 | _ => dstRegAt 225) = some (w32 val) ∧
    t.regs (dstRegAt 192) = some (w32 c.tl) ∧
    t.regs (dstRegAt 193) = some (.pred (skipFirst p L g))
  | .loop =>
    t.regs (dstRegAt 263) = some (.pred (scmpi .gt .u lane 15)) ∧
    t.regs (dstRegAt 264) = some (.pred (scmpi .gt .u lane 7)) ∧
    t.regs (dstRegAt 265) = some (.pred (scmpi .gt .u lane 3)) ∧
    t.regs (dstRegAt 266) = some (.pred (scmpi .gt .u lane 1)) ∧
    t.regs (dstRegAt 267) = some (.pred (scmpi .eq .b lane 0)) ∧
    t.regs (match step with
      | 0 => dstRegAt 192 | 1 => dstRegAt 270 | 2 => dstRegAt 273 | 3 => dstRegAt 276
      | 4 => dstRegAt 279 | _ => dstRegAt 225) = some (w32 val) ∧
    t.regs (dstRegAt 192) = some (w32 c.tl)
  | .second =>
    t.regs (dstRegAt 1765) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 1766) = some (.pred (scmpi .gt .u lane 15)) ∧
    t.regs (dstRegAt 1767) = some (.pred (scmpi .gt .u lane 7)) ∧
    t.regs (dstRegAt 1768) = some (.pred (scmpi .gt .u lane 3)) ∧
    t.regs (dstRegAt 1769) = some (.pred (scmpi .gt .u lane 1)) ∧
    t.regs (dstRegAt 1770) = some (.pred (scmpi .eq .b lane 0)) ∧
    t.regs (match step with
      | 0 => dstRegAt 1753 | 1 => dstRegAt 1773 | 2 => dstRegAt 1776 | 3 => dstRegAt 1779
      | 4 => dstRegAt 1782 | _ => dstRegAt 1785) = some (w32 val) ∧
    t.regs (dstRegAt 1753) = some (w32 c.tl)
  | .loop2 =>
    t.regs (dstRegAt 1823) = some (.pred (scmpi .gt .u lane 15)) ∧
    t.regs (dstRegAt 1824) = some (.pred (scmpi .gt .u lane 7)) ∧
    t.regs (dstRegAt 1825) = some (.pred (scmpi .gt .u lane 3)) ∧
    t.regs (dstRegAt 1826) = some (.pred (scmpi .gt .u lane 1)) ∧
    t.regs (dstRegAt 1827) = some (.pred (scmpi .eq .b lane 0)) ∧
    t.regs (match step with
      | 0 => dstRegAt 1753 | 1 => dstRegAt 1830 | 2 => dstRegAt 1833 | 3 => dstRegAt 1836
      | 4 => dstRegAt 1839 | _ => dstRegAt 1785) = some (w32 val) ∧
    t.regs (dstRegAt 1753) = some (w32 c.tl)

/-- Packet-level registers (swizzled row bases, length, slot barrier base, `SzReady`). -/
@[expose] def PacketRegs (p : Params) (L : Launch) (g w : Nat) (v : V) (per : Per) (half : Bool)
    (szLim : Nat) (t : TState) : Prop :=
  let k := pk per half
  let len := if per = .prime then lenPrime L g v else v.len
  let szK := if half then k - 1 else k
  let lim := if half then 16 else szLim
  SetupRegs p L g v t ∧
  SzReady szK len lim t ∧
  match per, half with
  | .prime, false =>
    t.regs (dstRegAt 541) = some (w32 (lenPrime L g v)) ∧
    t.regs (dstRegAt 538) = some (.pred (not14 w))
  | .prime, true =>
    t.regs (dstRegAt 538) = some (.pred (not14 w)) ∧
    t.regs (dstRegAt 675) = some (w32 v.bq0) ∧
    t.regs (dstRegAt 803) = some (.pred (scmpi .lt .s v.su.r29 0))
  | .warm, false =>
    let r924 := rowsAt L g (andi (shl (tidW L g) 3) 56)
    WarmRegs L g w v t ∧
    t.regs (dstRegAt 958) = some (w32 (add32 (sbW L) (shl v.slot 3))) ∧
    t.regs (dstRegAt 991) = some (w32 (swz (addi r924 69632))) ∧
    t.regs (dstRegAt 995) = some (w32 (swz (addi r924 68608))) ∧
    t.regs (dstRegAt 1001) = some (w32 v.len)
  | .warm, true =>
    let s := nslot v.slot
    let r1006 := shl (tidW L g) 4
    let r1008 := add32 (sbW L) (andi r1006 1008)
    WarmRegs L g w v t ∧
    t.regs (dstRegAt 1140) = some (w32 s) ∧
    t.regs (dstRegAt 1204) = some (w32 (add32 (sbW L) (shl s 3))) ∧
    t.regs (dstRegAt 1227) = some (w32 r1006) ∧
    t.regs (dstRegAt 1233) = some (w32 (swz (addi r1008 69632))) ∧
    t.regs (dstRegAt 1237) = some (w32 (swz (addi r1008 68608))) ∧
    t.regs (dstRegAt 1142) = some (w32 (npar v.slot v.par))
  | .steady, false =>
    SteadyRegs p L g v t ∧
    t.regs (dstRegAt 1428) = some (w32 (add32 (sbW L) (shl v.slot 3))) ∧
    t.regs (dstRegAt 1467) = some (w32 v.len) ∧
    SteadyRowRegs L g t
  | .steady, true =>
    let s := nslot v.slot
    SteadyRegs p L g v t ∧
    t.regs (dstRegAt 1605) = some (w32 s) ∧
    t.regs (dstRegAt 1609) = some (w32 (add32 (sbW L) (shl s 3))) ∧
    t.regs (dstRegAt 1607) = some (w32 (npar v.slot v.par)) ∧
    SteadyRowRegs L g t

/-- Row-level registers for packet `k`, row `i`, at `xl` (`stage = 0`), `xh` (`stage = 1`),
or `cp` (`stage = 2`). -/
@[expose] def RowRegsAt (L : Launch) (g : Nat) (v : V) (per : Per) (half : Bool) (i : Fin 16)
    (stage : Fin 3) (t : TState) : Prop :=
  let k := pk per half
  let h : Fin 2 := ⟨i.val / 8, by omega⟩
  let len := if per = .prime then lenPrime L g v else v.len
  let off :=
    if per = .warm ∧ half then and64 (zext (shl (tidW L g) 4)) 112
    else wideU2 (andi (shl (tidW L g) 3) 56)
  let pair := v.x0 ||| v.x1 <<< 32
  let s := if half then nslot v.slot else v.slot
  let rOff := shl s 15
  let rDst0 := cpAsyncDstAt (cpPc k 0)
  let rDst1 := cpAsyncDstAt (cpPc k 1)
  let b0 := match per, half with
    | .prime, _ => swz (addi (rowBase L g) 68608)
    | .warm, false => add32 (swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 68608)) rOff
    | .warm, true => add32 (swz (addi (add32 (sbW L) (andi (shl (tidW L g) 4) 1008)) 68608)) rOff
    | .steady, _ => add32 (swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 68608)) rOff
  let b1 := match per, half with
    | .prime, _ => swz (addi (rowBase L g) 69632)
    | .warm, false => add32 (swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 69632)) rOff
    | .warm, true => add32 (swz (addi (add32 (sbW L) (andi (shl (tidW L g) 4) 1008)) 69632)) rOff
    | .steady, _ => add32 (swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 69632)) rOff
  t.regs (dstRegAt (lwPc k h)) = some (w32 v.l0) ∧
  t.regs (dst1RegAt (lwPc k h)) = some (w32 v.l1) ∧
  (i.val ≥ 1 ∨ stage.val = 2 → t.regs (srcRegAt (xlPc k 1 + 3) 1) = some (w64 off)) ∧
  (i.val ≥ 1 ∨ stage.val = 2 → t.regs rDst0 = some (w32 b0)) ∧
  (i.val ≥ 2 ∨ (i.val = 1 ∧ stage.val = 2) → t.regs rDst1 = some (w32 b1)) ∧
  (per ≠ .prime → (i.val = 0 ∧ stage.val = 2) ∨ (i.val = 1 ∧ stage.val < 2) →
    t.regs (srcRegAt (xlPc k 1 + 4) 1) = some (w32 rOff)) ∧
  (¬ half → stage.val < 2 →
    t.regs (srcRegAt (cpPc k i - 1) 2) = some (.pred (scmpi .gt .s len (8 * i.val)))) ∧
  (stage.val = 1 → t.regs (dstRegAt (xlPc k i)) = some (w32 v.x0)) ∧
  (stage.val = 2 → t.regs (cpAsyncSrcAt (cpPc k i)) = some (w64 (add64 pair off)))

/-- TMA group registers live across `tw`, `te`, `ta`, `tc` for group `t : Fin 7`. -/
@[expose] def TmaRegsAt (p : Params) (L : Launch) (g w : Nat) (v : V) (tg : Fin 7)
    (t : TState) : Prop :=
  SetupRegs p L g v t ∧
  (if tg.val < 4 then
    t.regs (dstRegAt 538) = some (.pred (not14 w)) ∧
    t.regs (dstRegAt 675) = some (w32 v.bq0) ∧
    SzReady 0 (lenPrime L g v) 16 t
  else if tg.val < 6 then
    WarmRegs L g w v t ∧
    t.regs (dstRegAt 1140) = some (w32 (nslot v.slot)) ∧
    t.regs (dstRegAt 1142) = some (w32 (npar v.slot v.par)) ∧
    SzReady 2 v.len 16 t
  else
    RingRegs v t ∧
    t.regs (dstRegAt 675) = some (w32 v.bq0) ∧
    t.regs (dstRegAt 907) = some (w32 v.r56) ∧
    t.regs (dstRegAt 912) = some (w32 (shru v.su.r29 31)) ∧
    t.regs (dstRegAt 1354) = some (w32 (warmRounds v))) ∧
  match tg with
  | 0 =>
    t.regs (mbarAddrAt (twPc 0)) = some (w32 (addi (sbW L) 16)) ∧
    t.regs (mbarParAt (twPc 0)) = some (w32 (i32 1))
  | 1 =>
    t.regs (cpTensorBarAt (tcPc 1 0)) = some (w32 (addi (sbW L) 320)) ∧
    t.regs (mbarAddrAt (twPc 1)) = some (w32 (addi (sbW L) 336)) ∧
    t.regs (mbarParAt (twPc 1)) = some (w32 (i32 1))
  | 2 =>
    t.regs (mbarAddrAt (twPc 2)) = some (w32 (addi (sbW L) 24)) ∧
    t.regs (mbarParAt (twPc 2)) = some (w32 (i32 1))
  | 3 =>
    t.regs (mbarAddrAt (twPc 3)) = some (w32 (addi (sbW L) 344)) ∧
    t.regs (mbarParAt (twPc 3)) = some (w32 (i32 1))
  | 4 =>
    t.regs (cpTensorBarAt (tcPc 4 0)) = some (w32 (addi (sbW L) 320)) ∧
    t.regs (mbarAddrAt (twPc 4)) = some (w32 (addi (sbW L) 336))
  | 5 =>
    t.regs (mbarAddrAt (twPc 5)) = some (w32 (addi (sbW L) 344))
  | 6 =>
    t.regs (cpTensorBarAt (tcPc 6 0)) = some (w32 (addi (sbW L) 320)) ∧
    t.regs (mbarAddrAt (twPc 6)) = some (w32 (addi (sbW L) 336))

/-- The first (column) box coordinate of copy `c` of the Bias groups (1, 3, 4, 5, 6): the key
block of the group's round, `128` columns per round, `64 c` within it. -/
@[expose] def biasCol (v : V) (tg : Fin 7) (c : Fin 2) : BitVec 64 :=
  let o : Int := 64 * c.val
  if tg.val = 1 then sub32 (i32 (1152 + o)) (shl (max32 v.su.r29 (i32 0)) 7)
  else if tg.val = 3 then i32 (1152 + o)
  else if tg.val = 4 then
    add32 (shl (r32 (shru v.su.r29 31) - add32 (max32 v.su.r29 (i32 0)) v.rnd) 7)
      (i32 (if c.val = 0 then 1024 else 1088))
  else if tg.val = 5 then sub32 (i32 (1024 + o)) (shl v.rnd 7)
  else sub32 (i32 (1152 + o)) (shl (warmRounds v) 7)

/-- The box coordinates of copy `c` of a TMA group: for the Q groups (0 and 2, Q stage `tg / 2`)
column `64 c`, the stage's first row `q0 + 256 row (+ 128)` and the head; for the Bias groups
(stage 0: 1, 4, 6; stage 1: 3, 5) the round's key block (`biasCol`), the stage's first row and
the head. -/
@[expose] def QBoxRegs (v : V) (tg : Fin 7) (c : Fin 2) (t : TState) : Prop :=
  (tg.val = 0 ∨ tg.val = 2 →
    t.regs (cpTensorCoordAt (tcPc tg c) 0) = some (w32 (i32 (64 * c.val))) ∧
    t.regs (cpTensorCoordAt (tcPc tg c) 1) = some (w32 (if tg.val = 0 then
      add32 v.sc.c0 v.su.r741 else truncBits 32 (add32 v.sc.c0 v.su.r741 + i32 128))) ∧
    t.regs (cpTensorCoordAt (tcPc tg c) 2) = some (w32 v.co.head)) ∧
  (tg.val ≠ 0 → tg.val ≠ 2 →
    t.regs (cpTensorCoordAt (tcPc tg c) 0) = some (w32 (biasCol v tg c)) ∧
    t.regs (cpTensorCoordAt (tcPc tg c) 1) = some (w32 (if tg.val = 3 ∨ tg.val = 5 then
      truncBits 32 (add32 v.sc.c0 v.su.r741 + i32 128) else add32 v.sc.c0 v.su.r741)) ∧
    t.regs (cpTensorCoordAt (tcPc tg c) 2) = some (w32 v.co.head))

/-- Per-site register invariant of the loader machine. -/
@[expose] def SiteRegs (p : Params) (L : Launch) (g w : Nat) (d : D) (t : TState) : Prop :=
  let v := d.v
  let c := v.sc
  match d.site with
  | .setmax => t.regs (dstRegAt 178) = some (b32 p.batch)
  | .word k =>
    ScanRegs p L g c k t ∧ (scanLate k → RingRegs v t) ∧ WordAddrRegs p L g c k t
  | .down k =>
    ScanRegs p L g c k t ∧ (scanLate k → RingRegs v t) ∧
    match k with
    | .first => t.regs (dstRegAt 182) = some (w32 c.w)
    | .loop => t.regs (dstRegAt 241) = some (w32 c.w) ∧
        t.regs (dstRegAt 246) = some (.pred (scmpi .eq .b (laneW L g) 31))
    | .second => t.regs (dstRegAt 1746) = some (w32 c.w)
    | .loop2 => t.regs (dstRegAt 1801) = some (w32 c.w) ∧
        t.regs (dstRegAt 1806) = some (.pred (scmpi .eq .b (laneW L g) 31))
  | .up k j => ScanRegs p L g c k t ∧ (scanLate k → RingRegs v t) ∧ UpRegs p L g c k j.val t
  | .total k => ScanRegs p L g c k t ∧ (scanLate k → RingRegs v t) ∧ UpRegs p L g c k 5 t
  | .vote false =>
    let r19 := sub32 c.cur (mul32 c.tot (headsW p))
    t.regs (dstRegAt 180) = some (w32 (laneW L g)) ∧
    t.regs (dstRegAt 205) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 296) = some (.pred (scmp .le .s (mad32 (prefixD L g c) (headsW p) r19)
      (ctaW L g))) ∧
    t.regs (dstRegAt 294) = some (w32 r19) ∧
    t.regs (dstRegAt 229) = some (w32 c.gx) ∧
    t.regs (dstRegAt 192) = some (w32 c.tl) ∧
    t.regs (dstRegAt 225) = some (w32 (prefixD L g c)) ∧
    t.regs (dstRegAt 193) = some (.pred (skipFirst p L g))
  | .pre false =>
    let r19 := sub32 c.cur (mul32 c.tot (headsW p))
    t.regs (dstRegAt 180) = some (w32 (laneW L g)) ∧
    t.regs (dstRegAt 205) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 294) = some (w32 r19) ∧
    t.regs (dstRegAt 192) = some (w32 c.tl) ∧
    t.regs (dstRegAt 225) = some (w32 (prefixD L g c)) ∧
    t.regs (dstRegAt 298) = some (w32 (popc c.bal)) ∧
    t.regs (dstRegAt 303) = some (w32 (addi (popc c.bal) (-1))) ∧
    t.regs (dstRegAt 178) = some (w32 (chosen c)) ∧
    t.regs (dstRegAt 193) = some (.pred (skipFirst p L g))
  | .tiles false =>
    let r19 := sub32 c.cur (mul32 c.tot (headsW p))
    t.regs (dstRegAt 180) = some (w32 (laneW L g)) ∧
    t.regs (dstRegAt 205) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 294) = some (w32 r19) ∧
    t.regs (dstRegAt 192) = some (w32 c.tl) ∧
    t.regs (dstRegAt 298) = some (w32 (popc c.bal)) ∧
    t.regs (dstRegAt 178) = some (w32 (chosen c)) ∧
    t.regs (dstRegAt 301) = some (w32 c.pv) ∧
    t.regs (dstRegAt 307) = some (w32 (paramW p.batch)) ∧
    t.regs (dstRegAt 306) = some (w32 (paramW 800)) ∧
    t.regs (dstRegAt 193) = some (.pred (skipFirst p L g))
  | .vote true =>
    let r19 := sub32 c.cur (mul32 c.tot (headsW p))
    RingRegs v t ∧ t.regs (dstRegAt 372) = some (w32 v.qp) ∧
    t.regs (dstRegAt 1854) = some (.pred (scmp .le .s (mad32 (prefixD L g c) (headsW p) r19)
      (ctaW L g))) ∧
    t.regs (dstRegAt 1753) = some (w32 c.tl) ∧
    t.regs (dstRegAt 1785) = some (w32 (prefixD L g c))
  | .pre true =>
    RingRegs v t ∧ t.regs (dstRegAt 372) = some (w32 v.qp) ∧
    t.regs (dstRegAt 1753) = some (w32 c.tl) ∧
    t.regs (dstRegAt 1785) = some (w32 (prefixD L g c)) ∧
    t.regs (dstRegAt 1856) = some (w32 (popc c.bal)) ∧
    t.regs (dstRegAt 1859) = some (w32 (addi (popc c.bal) (-1)))
  | .tiles true =>
    RingRegs v t ∧ t.regs (dstRegAt 372) = some (w32 v.qp) ∧
    t.regs (dstRegAt 1753) = some (w32 c.tl) ∧
    t.regs (dstRegAt 1856) = some (w32 (popc c.bal))
  | .q0 =>
    t.regs (dstRegAt 290) = some (w32 v.co.row) ∧
    t.regs (dstRegAt 291) = some (w32 v.co.head) ∧
    t.regs (dstRegAt 178) = some (w32 (chosen c)) ∧
    t.regs (dstRegAt 379) = some (wideS (chosen c)) ∧
    t.regs (dstRegAt 380) = some (addrS p.cuQBase (chosen c)) ∧
    t.regs (dstRegAt 355) = some (b64 16) ∧
    t.regs (dstRegAt 378) = some (MemExt.same.extendBits 64
      (cvtIntBits false .s 64 .s 32 (r32 (chosen c)))) ∧
    t.regs (dstRegAt 357) = some (w32 (andi (shru (tidW L g) 3) 7)) ∧
    t.regs (dstRegAt 359) = some (w32 (andi (shl (tidW L g) 3) 56)) ∧
    t.regs (dstRegAt 366) = some (w32 (swz (addi (rowBase L g) 68608))) ∧
    t.regs (dstRegAt 370) = some (w32 (swz (addi (rowBase L g) 69632))) ∧
    t.regs (dstRegAt 180) = some (w32 (laneW L g)) ∧
    t.regs (dstRegAt 193) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstRegAt 376) = some (b32 16) ∧
    t.regs (dstRegAt 377) = some (.pred false)
  | .q1 =>
    t.regs (dstRegAt 290) = some (w32 v.co.row) ∧
    t.regs (dstRegAt 291) = some (w32 v.co.head) ∧
    t.regs (dstRegAt 178) = some (w32 (chosen c)) ∧
    t.regs (dstRegAt 379) = some (wideS (chosen c)) ∧
    t.regs (dstRegAt 380) = some (addrS p.cuQBase (chosen c)) ∧
    t.regs (dstRegAt 381) = some (w32 c.c0) ∧
    t.regs (dstRegAt 355) = some (b64 16) ∧
    t.regs (dstRegAt 378) = some (MemExt.same.extendBits 64
      (cvtIntBits false .s 64 .s 32 (r32 (chosen c)))) ∧
    t.regs (dstRegAt 357) = some (w32 (andi (shru (tidW L g) 3) 7)) ∧
    t.regs (dstRegAt 359) = some (w32 (andi (shl (tidW L g) 3) 56)) ∧
    t.regs (dstRegAt 366) = some (w32 (swz (addi (rowBase L g) 68608))) ∧
    t.regs (dstRegAt 370) = some (w32 (swz (addi (rowBase L g) 69632))) ∧
    t.regs (dstRegAt 180) = some (w32 (laneW L g)) ∧
    t.regs (dstRegAt 193) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstRegAt 376) = some (b32 16) ∧
    t.regs (dstRegAt 377) = some (.pred false)
  | .uk =>
    t.regs (dstRegAt 290) = some (w32 v.co.row) ∧
    t.regs (dstRegAt 291) = some (w32 v.co.head) ∧
    t.regs (dstRegAt 178) = some (w32 (chosen c)) ∧
    t.regs (dstRegAt 384) = some (addrS p.usedKBase (chosen c)) ∧
    t.regs (dstRegAt 381) = some (w32 c.c0) ∧
    t.regs (dstRegAt 383) = some (w32 (sub32 c.c0 c.c1)) ∧
    t.regs (dstRegAt 355) = some (b64 16) ∧
    t.regs (dstRegAt 378) = some (MemExt.same.extendBits 64
      (cvtIntBits false .s 64 .s 32 (r32 (chosen c)))) ∧
    t.regs (dstRegAt 357) = some (w32 (andi (shru (tidW L g) 3) 7)) ∧
    t.regs (dstRegAt 359) = some (w32 (andi (shl (tidW L g) 3) 56)) ∧
    t.regs (dstRegAt 366) = some (w32 (swz (addi (rowBase L g) 68608))) ∧
    t.regs (dstRegAt 370) = some (w32 (swz (addi (rowBase L g) 69632))) ∧
    t.regs (dstRegAt 180) = some (w32 (laneW L g)) ∧
    t.regs (dstRegAt 193) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstRegAt 376) = some (b32 16) ∧
    t.regs (dstRegAt 377) = some (.pred false)
  | .pgLd per it =>
    SetupRegs p L g v t ∧ (per = .warm → WarmRegs L g w v t) ∧
    (per = .steady → SteadyRegs p L g v t) ∧ PgRegsAt p L g v per it 0 t
  | .pgSt per it =>
    SetupRegs p L g v t ∧ (per = .warm → WarmRegs L g w v t) ∧
    (per = .steady → SteadyRegs p L g v t) ∧ PgRegsAt p L g v per it 1 t
  | .rwSt per it =>
    SetupRegs p L g v t ∧ (per = .warm → WarmRegs L g w v t) ∧
    (per = .steady → SteadyRegs p L g v t) ∧ PgRegsAt p L g v per it 2 t
  | .slot per half =>
    let k := pk per half
    SetupRegs p L g v t ∧
    match per, half with
    | .prime, false =>
      t.regs (mbarAddrAt (slotPc 0)) = some (w32 (addi (sbW L) 56)) ∧
      t.regs (mbarParAt (slotPc 0)) = some (w32 (i32 1))
    | .prime, true =>
      SzReady 0 (lenPrime L g v) 16 t ∧
      t.regs (dstRegAt 538) = some (.pred (not14 w)) ∧
      t.regs (dstRegAt 675) = some (w32 v.bq0) ∧
      t.regs (mbarAddrAt (slotPc 1)) = some (w32 (addi (sbW L) 64)) ∧
      t.regs (mbarParAt (slotPc 1)) = some (w32 (i32 1))
    | .warm, false =>
      WarmRegs L g w v t ∧
      t.regs (dstRegAt 958) = some (w32 (add32 (sbW L) (shl v.slot 3))) ∧
      t.regs (mbarAddrAt (slotPc 2)) = some (w32 (addi (add32 (sbW L) (shl v.slot 3)) 56))
    | .warm, true =>
      WarmRegs L g w v t ∧ SzReady 2 v.len 16 t ∧
      t.regs (dstRegAt 1140) = some (w32 (nslot v.slot)) ∧
      t.regs (dstRegAt 1204) = some (w32 (add32 (sbW L) (shl (nslot v.slot) 3))) ∧
      t.regs (mbarAddrAt (slotPc 3)) =
        some (w32 (addi (add32 (sbW L) (shl (nslot v.slot) 3)) 56)) ∧
      t.regs (mbarParAt (slotPc 3)) = some (w32 (npar v.slot v.par))
    | .steady, false =>
      SteadyRegs p L g v t ∧
      t.regs (dstRegAt 1428) = some (w32 (add32 (sbW L) (shl v.slot 3))) ∧
      t.regs (mbarAddrAt (slotPc 4)) = some (w32 (addi (add32 (sbW L) (shl v.slot 3)) 56))
    | .steady, true =>
      SteadyRegs p L g v t ∧ SzReady 4 v.len 16 t ∧ SteadyRowRegs L g t ∧
      t.regs (dstRegAt 1605) = some (w32 (nslot v.slot)) ∧
      t.regs (dstRegAt 1609) = some (w32 (add32 (sbW L) (shl (nslot v.slot) 3))) ∧
      t.regs (mbarAddrAt (slotPc 5)) =
        some (w32 (addi (add32 (sbW L) (shl (nslot v.slot) 3)) 56)) ∧
      t.regs (mbarParAt (slotPc 5)) = some (w32 (npar v.slot v.par))
  | .ptP per half it =>
    SetupRegs p L g v t ∧ PtRegsAt p L v (pk per half) it 0 t ∧
    (half → SzReady (pk per false) (if per = .prime then lenPrime L g v else v.len) 16 t) ∧
    (per = .prime ∧ half → t.regs (dstRegAt 538) = some (.pred (not14 w)) ∧
      t.regs (dstRegAt 675) = some (w32 v.bq0)) ∧
    (per = .warm → WarmRegs L g w v t) ∧
    (per = .warm ∧ ¬ half → t.regs (dstRegAt 958) = some (w32 (add32 (sbW L) (shl v.slot 3)))) ∧
    (per = .warm ∧ half → t.regs (dstRegAt 1140) = some (w32 (nslot v.slot)) ∧
      t.regs (dstRegAt 1204) = some (w32 (add32 (sbW L) (shl (nslot v.slot) 3))) ∧
      t.regs (dstRegAt 1142) = some (w32 (npar v.slot v.par))) ∧
    (per = .steady → SteadyRegs p L g v t) ∧
    (per = .steady ∧ ¬ half → t.regs (dstRegAt 1428) = some (w32 (add32 (sbW L) (shl v.slot 3)))) ∧
    (per = .steady ∧ half → t.regs (dstRegAt 1605) = some (w32 (nslot v.slot)) ∧
      t.regs (dstRegAt 1609) = some (w32 (add32 (sbW L) (shl (nslot v.slot) 3))) ∧
      t.regs (dstRegAt 1607) = some (w32 (npar v.slot v.par)) ∧ SteadyRowRegs L g t)
  | .ptR per half it =>
    SetupRegs p L g v t ∧ PtRegsAt p L v (pk per half) it 1 t ∧
    (half → SzReady (pk per false) (if per = .prime then lenPrime L g v else v.len) 16 t) ∧
    (per = .prime ∧ half → t.regs (dstRegAt 538) = some (.pred (not14 w)) ∧
      t.regs (dstRegAt 675) = some (w32 v.bq0)) ∧
    (per = .warm → WarmRegs L g w v t) ∧
    (per = .warm ∧ ¬ half → t.regs (dstRegAt 958) = some (w32 (add32 (sbW L) (shl v.slot 3)))) ∧
    (per = .warm ∧ half → t.regs (dstRegAt 1140) = some (w32 (nslot v.slot)) ∧
      t.regs (dstRegAt 1204) = some (w32 (add32 (sbW L) (shl (nslot v.slot) 3))) ∧
      t.regs (dstRegAt 1142) = some (w32 (npar v.slot v.par))) ∧
    (per = .steady → SteadyRegs p L g v t) ∧
    (per = .steady ∧ ¬ half → t.regs (dstRegAt 1428) = some (w32 (add32 (sbW L) (shl v.slot 3)))) ∧
    (per = .steady ∧ half → t.regs (dstRegAt 1605) = some (w32 (nslot v.slot)) ∧
      t.regs (dstRegAt 1609) = some (w32 (add32 (sbW L) (shl (nslot v.slot) 3))) ∧
      t.regs (dstRegAt 1607) = some (w32 (npar v.slot v.par)) ∧ SteadyRowRegs L g t)
  | .ptS per half it =>
    SetupRegs p L g v t ∧ PtRegsAt p L v (pk per half) it 2 t ∧
    (half → SzReady (pk per false) (if per = .prime then lenPrime L g v else v.len) 16 t) ∧
    (per = .prime ∧ half → t.regs (dstRegAt 538) = some (.pred (not14 w)) ∧
      t.regs (dstRegAt 675) = some (w32 v.bq0)) ∧
    (per = .warm → WarmRegs L g w v t) ∧
    (per = .warm ∧ ¬ half → t.regs (dstRegAt 958) = some (w32 (add32 (sbW L) (shl v.slot 3)))) ∧
    (per = .warm ∧ half → t.regs (dstRegAt 1140) = some (w32 (nslot v.slot)) ∧
      t.regs (dstRegAt 1204) = some (w32 (add32 (sbW L) (shl (nslot v.slot) 3))) ∧
      t.regs (dstRegAt 1142) = some (w32 (npar v.slot v.par))) ∧
    (per = .steady → SteadyRegs p L g v t) ∧
    (per = .steady ∧ ¬ half → t.regs (dstRegAt 1428) = some (w32 (add32 (sbW L) (shl v.slot 3)))) ∧
    (per = .steady ∧ half → t.regs (dstRegAt 1605) = some (w32 (nslot v.slot)) ∧
      t.regs (dstRegAt 1609) = some (w32 (add32 (sbW L) (shl (nslot v.slot) 3))) ∧
      t.regs (dstRegAt 1607) = some (w32 (npar v.slot v.par)) ∧ SteadyRowRegs L g t)
  | .lw per half h =>
    let k := pk per half
    let len := if per = .prime then lenPrime L g v else v.len
    let off :=
      if per = .warm ∧ half then and64 (zext (shl (tidW L g) 4)) 112
      else wideU2 (andi (shl (tidW L g) 3) 56)
    let s := if half then nslot v.slot else v.slot
    let rOff := shl s 15
    PacketRegs p L g w v per half (8 * h.val) t ∧
    (¬ half → t.regs (srcRegAt (cpPc k ⟨8 * h.val, by omega⟩ - 1) 2) =
      some (.pred (scmpi .gt .s len (8 * (8 * h.val))))) ∧
    (h.val = 1 →
      t.regs (srcRegAt (xlPc k 1 + 3) 1) = some (w64 off) ∧
      t.regs (cpAsyncDstAt (cpPc k 0)) = some (w32 (match per, half with
        | .prime, _ => swz (addi (rowBase L g) 68608)
        | .warm, false =>
          add32 (swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 68608)) rOff
        | .warm, true =>
          add32 (swz (addi (add32 (sbW L) (andi (shl (tidW L g) 4) 1008)) 68608)) rOff
        | .steady, _ =>
          add32 (swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 68608)) rOff)) ∧
      t.regs (cpAsyncDstAt (cpPc k 1)) = some (w32 (match per, half with
        | .prime, _ => swz (addi (rowBase L g) 69632)
        | .warm, false =>
          add32 (swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 69632)) rOff
        | .warm, true =>
          add32 (swz (addi (add32 (sbW L) (andi (shl (tidW L g) 4) 1008)) 69632)) rOff
        | .steady, _ =>
          add32 (swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 69632)) rOff)))
  | .xl per half i =>
    PacketRegs p L g w v per half i.val t ∧ RowRegsAt L g v per half i 0 t
  | .xh per half i =>
    PacketRegs p L g w v per half i.val t ∧ RowRegsAt L g v per half i 1 t
  | .cp per half i _ =>
    PacketRegs p L g w v per half (i.val + 1) t ∧ RowRegsAt L g v per half i 2 t
  | .commit per half | .arrive per half =>
    PacketRegs p L g w v per half 16 t
  | .tw tg => TmaRegsAt p L g w v tg t
  | .te tg e =>
    TmaRegsAt p L g w v tg t ∧
    (tg.val = 6 → e.val ≠ 0 → t.regs (dstRegAt 1369) = some (w32 (shl (warmRounds v) 7))) ∧
    (tg.val = 3 → e.val ≠ 0 → t.regs (cpTensorCoordAt (tcPc 3 0) 1) =
      some (w32 (truncBits 32 (add32 v.sc.c0 v.su.r741 + i32 128))))
  | .ta tg =>
    TmaRegsAt p L g w v tg t ∧ t.regs (mbarTxAt (taPc tg)) = some (w32 (i32 32768))
  | .tc tg c =>
    TmaRegsAt p L g w v tg t ∧
    (tg.val = 6 → t.regs (dstRegAt 1369) = some (w32 (shl (warmRounds v) 7))) ∧
    t.regs (cpTensorMapAt (tcPc tg c)) = some (tmap (if tg.val = 0 ∨ tg.val = 2 then 9 else 11)) ∧
    QBoxRegs v tg c t ∧ t.regs (cpTensorPolAt (tcPc tg c)) = some (b64 0)
  | .dw k =>
    t.regs (dstRegAt 1862) = some (.pred (not14 w)) ∧
    t.regs (dstRegAt 372) = some (w32 v.qp) ∧
    match k with
    | 0 =>
      t.regs (mbarAddrAt 1866) = some (w32 (emptyAt L v.slot)) ∧
      RingRegs v t
    | 1 =>
      t.regs (mbarAddrAt 1877) = some (w32 (emptyAt L (nslot v.slot))) ∧
      t.regs (mbarParAt 1877) = some (w32 (npar v.slot v.par)) ∧
      t.regs (dstRegAt 1871) = some (w32 (nslot v.slot))
    | 2 =>
      t.regs (mbarAddrAt 1888) = some (w32 (emptyAt L (nslot (nslot v.slot)))) ∧
      t.regs (mbarParAt 1888) = some (w32 (npar (nslot v.slot) (npar v.slot v.par)))
  | .dq =>
    t.regs (mbarAddrAt 1893) = some (w32 (addi (sbW L) 24)) ∧
    t.regs (dstRegAt 372) = some (w32 v.qp)
  | .de => True
  | .da => t.regs (mbarTxAt 1900) = some (w32 (i32 32768))
  | .exit => True

/-- Concrete state predicate of the loader site machine. -/
@[expose] def AtD (p : Params) (L : Launch) (g w : Nat) (d : D) (t : TState) : Prop :=
  t.pc = d.site.pc ∧ t.fault = none ∧ t.sub = d.k.val ∧ t.acc = accOf d.k d.v.l0 ∧
  StartRegs p L g w t ∧ SiteRegs p L g w d t

/-- The loader warp `w` (14 or 15) as a Pure-PCC v5.3 `SiteMachine .deferred`. -/
@[expose, reducible]
def code (p : Params) (L : Launch) (g w : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g where
  D := D
  init := D.mk' .setmax {}
  pc := (·.site.pc)
  sub := (·.k.val)
  AtD := AtD p L g w
  atD_pc h := h.1
  atD_fault h := h.2.1
  guardOk _ gd := gd = none
  guardOk_sound _ h := by subst h; rfl
  inv d := d.k = 0 ∨ d.site.midOk d.k
  next := succ p L g w

/-- **The loader warps' fragment** (warp `wOf b`, 15 for `true` and 14 for `false`). -/
@[expose, reducible]
def F (p : Params) (L : Launch) (g : Nat) (b : Bool) :
    SiteMachine .deferred kernel Assumptions.all L g :=
  code p L g (wOf b)

/-! ### Event-shape table (`Ev`, matching `Loader/Shape.lean`, Flow-free) -/

/-- The footprint of a 4-byte global read at address `n`. -/
@[expose] def wordAcc (n : Nat) : Acc := { loc := ⟨.global, 0, n⟩, size := 4 }

/-- Shared-memory location at `x + off` (32-bit wrapped) in the thread's CTA. -/
@[expose] def smLoc (L : Launch) (g : Nat) (x : BitVec 64) (off : Int) : Loc :=
  ⟨.shared, g / L.block, wrapAddr 32 x off⟩

/-- Element `j` of `n` bytes of a local access at `x + off`. -/
@[expose] def lacc (g : Nat) (x : BitVec 64) (off : Int) (n j : Nat) : Acc :=
  { loc := (⟨.local, g, wrapAddr 64 x off⟩ : Loc).at (n * j), size := n, elem := j }

/-- Partial sum at step `j` of a scheduler scan. -/
@[expose] def partialAt (L : Launch) (g : Nat) (c : SchedD) (j : Nat) : BitVec 64 :=
  let lane := laneW L g
  let s1 := ps1 lane c.tl c.u1
  let s2 := psk lane s1 c.u2 1
  let s3 := psk lane s2 c.u4 3
  let s4 := psk lane s3 c.u8 7
  match j with
  | 0 => c.tl | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | _ => psk lane s4 c.u16 15

/-- Ballot predicate at a scheduler `vote` site. -/
@[expose] def votePred (p : Params) (L : Launch) (g : Nat) (c : SchedD) : Bool :=
  scmp .le .s (mad32 (prefixD L g c) (headsW p) (sub32 c.cur (mul32 c.tot (headsW p)))) (ctaW L g)

/-- Expected shared destination base word and offset for `cp.async` copy `(per, half, i, c)`. -/
@[expose] def cpDstWord (L : Launch) (g : Nat) (v : V) (per : Per) (half : Bool) : BitVec 64 :=
  let s := if half then nslot v.slot else v.slot
  let rOff := shl s 15
  match per, half with
  | .prime, _ => swz (addi (rowBase L g) 68608)
  | .warm, false => add32 (swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 68608)) rOff
  | .warm, true =>
    add32 (swz (addi (add32 (sbW L) (andi (shl (tidW L g) 4) 1008)) 68608)) rOff
  | .steady, _ => add32 (swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 68608)) rOff

@[expose] def cpDstWordOdd (L : Launch) (g : Nat) (v : V) (per : Per) (half : Bool) : BitVec 64 :=
  let s := if half then nslot v.slot else v.slot
  let rOff := shl s 15
  match per, half with
  | .prime, _ => swz (addi (rowBase L g) 69632)
  | .warm, false => add32 (swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 69632)) rOff
  | .warm, true =>
    add32 (swz (addi (add32 (sbW L) (andi (shl (tidW L g) 4) 1008)) 69632)) rOff
  | .steady, _ => add32 (swz (addi (rowsAt L g (andi (shl (tidW L g) 3) 56)) 69632)) rOff

@[expose] def cpDstOff (per : Per) (half : Bool) (i : Fin 16) (c : Fin 2) : Int :=
  ((2048 * (i.val / 2) + 16384 * c.val + if per = .prime ∧ half then 32768 else 0 : Nat) : Int)

@[expose] def cpOff (c : Fin 2) : Int := if c.val = 0 then 0 else 128

/-- Expected wait barrier address word and parity word at a wait site. -/
@[expose] def waitWords (L : Launch) (v : V) : Site → BitVec 64 × BitVec 64
  | .slot .prime false => (addi (sbW L) 56, i32 1)
  | .slot .prime true => (addi (sbW L) 64, i32 1)
  | .slot .warm false => (addi (add32 (sbW L) (shl v.slot 3)) 56, v.par)
  | .slot .warm true => (addi (add32 (sbW L) (shl (nslot v.slot) 3)) 56, npar v.slot v.par)
  | .slot .steady false => (addi (add32 (sbW L) (shl v.slot 3)) 56, v.par)
  | .slot .steady true => (addi (add32 (sbW L) (shl (nslot v.slot) 3)) 56, npar v.slot v.par)
  | .tw 0 => (addi (sbW L) 16, i32 1)
  | .tw 1 => (addi (sbW L) 336, i32 1)
  | .tw 2 => (addi (sbW L) 24, i32 1)
  | .tw 3 => (addi (sbW L) 344, i32 1)
  | .tw 4 => (addi (sbW L) 336, v.bq0)
  | .tw 5 => (addi (sbW L) 344, v.bq1)
  | .tw 6 => (addi (sbW L) 336, v.bq0)
  | .dw 0 => (emptyAt L v.slot, v.par)
  | .dw 1 => (emptyAt L (nslot v.slot), npar v.slot v.par)
  | .dw 2 => (emptyAt L (nslot (nslot v.slot)), npar (nslot v.slot) (npar v.slot v.par))
  | .dq => (addi (sbW L) 24, v.qp)
  | _ => (0, 0)

/-- Expected barrier address word and offset for a TMA group `t`. -/
@[expose] def tmaBarSpec (L : Launch) : Fin 7 → BitVec 64 × Int
  | 0 => (sbW L, 0)
  | 1 => (addi (sbW L) 320, 0)
  | 2 => (sbW L, 8)
  | 3 => (sbW L, 328)
  | 4 => (addi (sbW L) 320, 0)
  | 5 => (sbW L, 328)
  | 6 => (addi (sbW L) 320, 0)

/-- **The event-shape table of the loader.** -/
@[expose] def Ev (p : Params) (L : Launch) (g _w : Nat) (d : D) (e : Event) : Prop :=
  let v := d.v
  let c := v.sc
  match d.site with
  | .setmax => ∃ inc n inst, e.kind = .setMaxReg inc n inst
  | .word .first | .word .second =>
    (∃ bs, e.kind = .rd (wordAcc (truncBits 64 (vbits (addrU p.cuQBase (laneW L g)))).toNat) bs) ∨
      ∃ f, e.kind = .ub f
  | .word .loop | .word .loop2 =>
    (∃ bs, e.kind = .rd (wordAcc (truncBits 64 (vbits (addrS p.cuQBase
      (reqOf L g c.grp)))).toNat) bs) ∨ ∃ f, e.kind = .ub f
  | .down _ => ∃ recv ok, e.kind = .shfl .down (w32 c.w) 1 31 recv ok
  | .up _ j => ∃ recv ok, e.kind = .shfl .up (w32 (partialAt L g c j.val)) (2 ^ j.val) 0 recv ok
  | .total _ => ∃ recv ok, e.kind = .shfl .idx (w32 (partialAt L g c 5)) 31 31 recv ok
  | .vote _ => ∃ b, e.kind = .vote (2 ^ 32 - 1) (votePred p L g c) b
  | .pre _ => ∃ recv ok, e.kind = .shfl .idx (w32 (partialAt L g c 5))
    (addi (popc c.bal) (-1)).toNat 31 recv ok
  | .tiles _ => ∃ recv ok, e.kind = .shfl .idx (w32 c.tl) (popc c.bal).toNat 31 recv ok
  | .q0 =>
    (∃ bs, e.kind = .rd (wordAcc (vbits (addrS p.cuQBase (chosen c))).toNat) bs) ∨
      ∃ f, e.kind = .ub f
  | .q1 =>
    (∃ bs, e.kind = .rd (wordAcc (vbits (addrS p.cuQBase (chosen c)) +
      BitVec.ofInt 64 4).toNat) bs) ∨ ∃ f, e.kind = .ub f
  | .uk =>
    (∃ bs, e.kind = .rd (wordAcc (vbits (addrS p.usedKBase (chosen c))).toNat) bs) ∨
      ∃ f, e.kind = .ub f
  | .pgLd per it =>
    let base := if per = .prime then v.su.rd11 else ptRow p v
    let r1 := pgIdx (row0 p L g v per it)
    (∃ bs, e.kind = .rd (wordAcc (add64 base (wide4 r1)).toNat) bs) ∨ ∃ f, e.kind = .ub f
  | .pgSt _ it =>
    (∃ v', storeValue 32 (w32 v.pw) = .ok v' ∧
      e.kind = .wr (lacc g (add64 (lb L 96) (wideU4 (i32 it.val))) 0 4 0) v'.toBytes) ∨
      ∃ f, e.kind = .ub f
  | .rwSt per it =>
    let r0 := row0 p L g v per it
    let r1 := pgIdx r0
    let rv := sub32 r0 (mul32 r1 (i32 16))
    (∃ v', storeValue 32 (w32 rv) = .ok v' ∧
      e.kind = .wr (lacc g (add64 (lb L 64) (wideU4 (i32 it.val))) 0 4 0) v'.toBytes) ∨
      ∃ f, e.kind = .ub f
  | .slot _ _ | .tw _ | .dw _ | .dq =>
    let wp := waitWords L v d.site
    ∃ ok, e.kind = .wait (smLoc L g wp.1 0) ((truncBits 32 wp.2).toNat % 2) ok true .cta
  | .ptP _ _ it =>
    ∃ bs, e.kind = .rd (lacc g (add64 (lb L 96) (shl64 (m64 it.val) 2)) 0 4 0) bs
  | .ptR _ _ it =>
    ∃ bs, e.kind = .rd (lacc g (add64 (lb L 64) (shl64 (m64 it.val) 2)) 0 4 0) bs
  | .ptS per half it =>
    let k := pk per half
    let lay := if k % 2 = 0 then p.kLayout else p.vLayout
    let base := if k % 2 = 0 then v.su.rd12 else v.su.rd13
    let dst := if k = 2 ∨ k = 4 then lb L 32 else lb L 0
    let ad := add64 base (shl64 (mad64 (BitVec.ofNat 64 lay.rowStride) (sx32 v.lr)
      (mul64 (BitVec.ofNat 64 lay.pageStride) (sx32 v.lp))) 1)
    (∃ v', storeValue 64 (w64 ad) = .ok v' ∧
      e.kind = .wr (lacc g (add64 dst (shl64 (m64 it.val) 3)) 0 8 0) v'.toBytes) ∨
      ∃ f, e.kind = .ub f
  | .lw per half h =>
    let k := pk per half
    let base := if k = 2 ∨ k = 4 then lb L 32 else lb L 0
    let off : Int := if h.val = 0 then 0 else 8
    ∃ bs, e.kind = .rd (lacc g base off 4 d.k.val) bs
  | .xl _ _ i => ∃ recv ok, e.kind = .shfl .idx (w32 v.l0) (i.val % 8) 6175 recv ok
  | .xh _ _ i => ∃ recv ok, e.kind = .shfl .idx (w32 v.l1) (i.val % 8) 6175 recv ok
  | .cp per half i c =>
    let pair := v.x0 ||| v.x1 <<< 32
    let off :=
      if per = .warm ∧ half then and64 (zext (shl (tidW L g) 4)) 112
      else wideU2 (andi (shl (tidW L g) 3) 56)
    let dstW := if i.val % 2 = 0 then cpDstWord L g v per half else cpDstWordOdd L g v per half
    (∃ n, e.kind = .copy ⟨{ loc := ⟨.global, 0, (add64 pair off +
      BitVec.ofInt 64 (cpOff c)).toNat⟩, size := n },
      { loc := smLoc L g dstW (cpDstOff per half i c), size := 16 },
      .asyncGroup, .whole, none, true, none⟩) ∨ ∃ f, e.kind = .ub f
  | .commit _ _ => e.kind = .asyncCommit
  | .arrive per half =>
    let bar := match per, half with
      | .prime, false => smLoc L g (sbW L) 32
      | .prime, true => smLoc L g (sbW L) 40
      | .warm, false => smLoc L g (add32 (sbW L) (shl v.slot 3)) 32
      | .warm, true => smLoc L g (add32 (sbW L) (shl (nslot v.slot) 3)) 32
      | .steady, false => smLoc L g (add32 (sbW L) (shl v.slot 3)) 32
      | .steady, true => smLoc L g (add32 (sbW L) (shl (nslot v.slot) 3)) 32
    e.kind = .asyncArrive bar true
  | .te _ _ | .de =>
    (∃ inst ld, e.pc = d.site.pc ∧ e.kind = .elect (2 ^ 32 - 1) inst ld) ∨ ∃ f, e.kind = .ub f
  | .ta tg =>
    let bs := tmaBarSpec L tg
    e.kind = .arrive (smLoc L g bs.1 bs.2) 32768 1 true .cta
  | .da => e.kind = .arrive (smLoc L g (sbW L) 8) 32768 1 true .cta
  | .tc tg _ =>
    let bs := tmaBarSpec L tg
    (∃ a s, e.kind = .tensorIssue a s ∧ s.mbar = smLoc L g bs.1 bs.2) ∨ ∃ f, e.kind = .ub f
  | .exit => e.kind = .exit

end
end PTX.Kernels.TmlFa4Fwd.Proof.Loader

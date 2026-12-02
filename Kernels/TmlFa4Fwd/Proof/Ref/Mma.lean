-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Assumptions
public import Kernels.TmlFa4Fwd.Proof.Contracts
public import Kernels.TmlFa4Fwd.Proof.Lib.Arith32
public import Lemmas.V5.Core.Values
public import Lemmas.V5.Machine
public import Lemmas.V5.Glue

public section

/-! # Pure-PCC v5.3 MMA warp site machine (`Ref/Mma.lean`)

Warp 12 runs from its `setmaxnreg` and Tensor Memory allocation (`Start`, pcs 1907..1910) through
named barrier 2 (`bar1`), allocation-address load (`ldAlloc`), Q-descriptor broadcast (`bcast`),
the persistent scheduler's first pass, the request reads (`q0`, `q1`, `uk`), the QK/PV MMA
pipeline (`wt`, `sh`, `eq`, `qk`, `ep`, `pv`, `mw`, `ce`, `cm`), the scheduler's second pass, and
teardown (`relinq`, `bar2`, `dealloc`, `exit`).

Uses `PTX.V5.SiteMachine .deferred` and `SiteMachine.branch` with semantic register anchors
extracted from `Decoded.kernel` (zero `Lemmas/Flow`, zero `Cert`, zero `Ref.Live`, zero
`factsFrom`, zero raw numeric register tuples). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Mma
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
    | _ => 0
  | none => 0

/-- Guard predicate register of the instruction at `pc`. -/
@[expose] def guardRegAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => (ins.guard.map Prod.fst).getD 0
  | none => 0

/-- Accumulator TMEM register (`d`) of a `tcgen05.mma` instruction at `pc`. -/
@[expose] def mmaDAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins => match ins.op with | .tcMma m => m.d | _ => 0
  | none => 0

/-- A-operand TMEM register of a `tcgen05.mma` instruction at `pc`. -/
@[expose] def mmaATmemAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .tcMma m => match m.a with | .tmem r _ => r | _ => 0
    | _ => 0
  | none => 0

/-- B-descriptor register of a `tcgen05.mma` instruction at `pc`. -/
@[expose] def mmaBAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .tcMma m => match m.bdesc with | .reg r => r | _ => 0
    | _ => 0
  | none => 0

/-- Instruction-descriptor register of a `tcgen05.mma` instruction at `pc`. -/
@[expose] def mmaIdescAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .tcMma m => match m.idesc with | .reg r => r | _ => 0
    | _ => 0
  | none => 0

/-- Accumulate-enable predicate register of a `tcgen05.mma` instruction at `pc`. -/
@[expose] def mmaEnAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .tcMma m => match m.enableD with | .reg r => r | _ => 0
    | _ => 0
  | none => 0

/-! ### Scheduler state and 32-bit word arithmetic (Flow-free) -/

/-- Whether a scan belongs to the scheduler's second pass. -/
@[expose] def scanLate : Scan → Bool
  | .second | .loop2 => true
  | _ => false

/-- The scheduler's scan state (same fields as `Epilogue.D` without its `site`). -/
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

abbrev ctaW (L : Launch) (g : Nat) : BitVec 64 := BitVec.ofNat 64 (g / L.block)
abbrev laneW (L : Launch) (g : Nat) : BitVec 64 := truncBits 32 (BitVec.ofNat 64 (laneOf L g))
abbrev paramW (n : Nat) : BitVec 64 := truncBits 32 (BitVec.ofNat 64 n)
abbrev headsW (p : Params) : BitVec 64 := paramW p.heads
abbrev ori (x : BitVec 64) (n : Int) : BitVec 64 := r32 x ||| i32 n
abbrev xori (x : BitVec 64) (n : Int) : BitVec 64 := r32 x ^^^ i32 n
abbrev neg32 (x : BitVec 64) : BitVec 64 := truncBits 32 (0 - r32 x)
abbrev sbW (L : Launch) : BitVec 64 := BitVec.ofNat 64 L.sharedBase
abbrev sbi (L : Launch) (n : Int) : Value := .bits 32 (addi (sbW L) n)
abbrev w32 (x : BitVec 64) : Value := .bits 32 x

@[expose] def vbits : Value → BitVec 64
  | .bits _ x => x
  | _ => 0

@[expose] def wordAcc (n : Nat) : Acc := { loc := globalLoc n, size := 4 }

@[expose] def smLoc (L : Launch) (g : Nat) (x : BitVec 64) (off : Int) : Loc :=
  ⟨.shared, g / L.block, (truncBits 32 (truncBits 32 x + BitVec.ofInt 64 off)).toNat⟩

@[expose] def tilesOf (dn w : BitVec 64) : BitVec 64 :=
  let r := sub32 dn w
  let s := add32 r (shru (shrs r 31) 24)
  add32 (shrs s 8) (sel (scmpi .gt .s r (-1) && scmp .ne .b r (andi s (-256))) (i32 1) (i32 0))

abbrev ps1 (lane tl u : BitVec 64) : BitVec 64 := add32 (sel (scmpi .eq .b lane 0) (i32 0) u) tl
abbrev psk (lane s u : BitVec 64) (k : Int) : BitVec 64 :=
  add32 s (sel (scmpi .gt .u lane k) u (i32 0))

abbrev prefixOf (lane tl u1 u2 u4 u8 u16 : BitVec 64) : BitVec 64 :=
  psk lane (psk lane (psk lane (psk lane (ps1 lane tl u1) u2 1) u4 3) u8 7) u16 15

abbrev addrU (base : Nat) (i : BitVec 64) : Value :=
  .bits 64 (truncBits 64 (truncBits 64 (BitVec.ofNat 64 base) +
    truncBits 64 (BitVec.ofNat 64 ((r32 i).toNat * (i32 4).toNat))))

abbrev addrS (base : Nat) (i : BitVec 64) : Value :=
  .bits 64 (truncBits 64 (truncBits 64 (BitVec.ofNat 64 base) +
    truncBits 64 (truncBits (2 * 32)
      (BitVec.ofInt 64 (toSigned 32 (r32 i) * toSigned 32 (i32 4))))))

abbrev wideS (i : BitVec 64) : Value :=
  .bits 64 (truncBits (2 * 32) (BitVec.ofInt 64 (toSigned 32 (r32 i) * toSigned 32 (i32 4))))

@[expose] def batchOf (p : Params) (late : Bool) : BitVec 64 :=
  if late then paramW p.batch else BitVec.ofNat 64 p.batch

@[expose] def skipFirst (p : Params) (L : Launch) (g : Nat) : Bool :=
  !(scmpi .ne .b (laneW L g) 31 && scmp .lt .s (laneW L g) (BitVec.ofNat 64 p.batch))

abbrev reqOf (L : Launch) (g : Nat) (grp : BitVec 64) : BitVec 64 :=
  add32 (addi grp 31) (laneW L g)

@[expose] def skipLoop (p : Params) (L : Launch) (g : Nat) (late : Bool) (grp : BitVec 64) : Bool :=
  scmpi .eq .b (laneW L g) 31 || scmp .ge .s (reqOf L g grp) (batchOf p late)

@[expose] def tlOf (p : Params) (L : Launch) (g : Nat) (k : Scan) (d : SchedD)
    (x : BitVec 64) : BitVec 64 :=
  match k with
  | .first | .second => sel (skipFirst p L g) (i32 0) (tilesOf x d.w)
  | .loop => sel (skipLoop p L g false d.grp) (i32 0) (tilesOf x d.w)
  | .loop2 => sel (skipLoop p L g true d.grp) (i32 0) (tilesOf x d.w)

abbrev prefixD (L : Launch) (g : Nat) (d : SchedD) : BitVec 64 :=
  prefixOf (laneW L g) d.tl d.u1 d.u2 d.u4 d.u8 d.u16

@[expose] def partialAt (L : Launch) (g : Nat) (d : SchedD) (j : Nat) : BitVec 64 :=
  let lane := laneW L g
  let s1 := ps1 lane d.tl d.u1
  let s2 := psk lane s1 d.u2 1
  let s3 := psk lane s2 d.u4 3
  let s4 := psk lane s3 d.u8 7
  match j with
  | 0 => d.tl | 1 => s1 | 2 => s2 | 3 => s3 | 4 => s4 | _ => psk lane s4 d.u16 15

@[expose] def votePred (p : Params) (L : Launch) (g : Nat) (d : SchedD) : Bool :=
  scmp .le .s (mad32 (prefixD L g d) (headsW p) (sub32 d.cur (mul32 d.tot (headsW p))))
    (ctaW L g)

abbrev chosen (d : SchedD) : BitVec 64 := add32 (popc d.bal) d.gx

@[expose] def loopOf (late : Bool) : Scan := if late then .loop2 else .loop

@[expose] def ceil128 (x : BitVec 64) : BitVec 64 :=
  let s := add32 x (shru (shrs x 31) 25)
  add32 (shrs s 7) (sel (scmpi .gt .s x (-1) && scmp .ne .b x (andi s (-128))) (i32 1) (i32 0))

structure Coords where
  row : BitVec 64
  n1 : BitVec 64
  d1 : BitVec 64
  n2 : BitVec 64
  d2 : BitVec 64

@[expose] def coords (p : Params) (L : Launch) (g : Nat) (c : SchedD) : Coords :=
  let heads := headsW p
  let k := paramW 800
  let r126 := sub32 c.cur (mul32 c.tot heads)
  let r1445 := sub32 (ctaW L g) (add32 r126 c.pv)
  let r1446 := shl c.nt 8
  let r1454 := sel (scmp .gt .s (shrs r1446 3) k) (sel (scmp .gt .s (shrs r1446 4) k)
    (sel (scmp .gt .s (shrs r1446 5) k) (sel (scmp .gt .s (shrs r1446 6) k) (i32 1) (i32 2))
      (i32 4)) (i32 8)) (i32 16)
  let r1455 := min32 r1454 heads
  let r1456 := mul32 r1455 c.nt
  let r1461 := fdiv r1445 r1456
  let r1463 := sub32 r1445 (mul32 r1461 r1456)
  let r1464 := mul32 r1461 r1455
  let r1467 := sel (scmp .gt .s (add32 r1464 r1455) heads) (sub32 heads r1464) r1455
  let r1468 := sdiv r1463 r1467
  let r1471 := sel (scmp .eq .b r1463 (mul32 r1467 r1468) || scmpi .gt .s (xor32 r1467 r1463) (-1))
    (i32 (-1)) (i32 0)
  ⟨addi (shl (add32 (sub32 c.nt r1468) r1471) 8) 256, r1445, r1456, r1463, r1467⟩

@[expose] def ukv (p : Params) (i : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 (p.kLength (r32 i).toNat)

/-! ### Matrix descriptors -/

abbrev dhi : BitVec 64 := i32 1073758272
abbrev desc (lo : BitVec 64) : Value := joinValue (.bits 32 lo) (.bits 32 dhi)

@[expose] def qoff (k : Fin 8) : Int := [0, 2, 4, 6, 1024, 1026, 1028, 1030].getD k.val 0

@[expose] def qlo (st : BitVec 64) (k : Fin 8) : BitVec 64 := if k = 0 then st else addi st (qoff k)

@[expose] def qinit (x : BitVec 64) (k : Fin 8) : BitVec 64 := qlo x k ||| dhi <<< 32

@[expose] def qstep (w : BitVec 64) (off : Int) : BitVec 64 :=
  addi (truncBits 32 w) off ||| truncBits 32 (BitVec.ofNat 64 (w.toNat / 2 ^ 32)) <<< 32

@[expose] def pvlo (st : BitVec 64) : Nat → BitVec 64
  | 0 => st
  | 6 => addi (addi st 640) 128
  | 7 => addi (addi (addi st 640) 128) 128
  | j => addi st (128 * j)

/-! ### Site PCs -/

@[expose] def Site.pc : Site → Nat
  | .bar1 => 1910
  | .ldAlloc => 1911
  | .bcast => 1916
  | .word k => match k with | .first => 1940 | .loop => 1999 | .second => 2653 | .loop2 => 2707
  | .down k => match k with | .first => 1941 | .loop => 2001 | .second => 2654 | .loop2 => 2709
  | .up k j => match k with
    | .first => 1960 + 4 * j.val | .loop => 2022 + 3 * j.val
    | .second => 2673 + 3 * j.val | .loop2 => 2730 + 3 * j.val
  | .total k => match k with | .first => 1980 | .loop => 2037 | .second => 2688 | .loop2 => 2745
  | .vote l => if l then 2756 else 2050
  | .pre l => if l then 2761 else 2057
  | .tiles l => if l then 2762 else 2061
  | .q0 => 2112
  | .q1 => 2113
  | .uk => 2116
  | .wt k => [2141, 2145, 2210, 2294, 2297, 2352, 2419, 2545, 2548, 2595].getD k.val 0
  | .sh k => [2151, 2152, 2214, 2307, 2308, 2310, 2361, 2423, 2425, 2558, 2559, 2561, 2599,
      2601].getD k.val 0
  | .eq b => [2153, 2215, 2363, 2464].getD b.val 0
  | .qk b j => [2197, 2259, 2407, 2508].getD b.val 0 + j.val
  | .ep b => [2311, 2426, 2562, 2602].getD b.val 0
  | .pv b j => [2319, 2434, 2570, 2610].getD b.val 0 + [0, 3, 6, 9, 12, 15, 21, 24].getD j.val 0
  | .mw b _ => [2335, 2450, 2586, 2626].getD b.val 0
  | .ce c => [2205, 2267, 2271, 2415, 2459, 2516, 2520, 2534, 2538, 2635, 2639, 2643].getD c.val 0
  | .cm c => [2208, 2270, 2274, 2418, 2462, 2519, 2523, 2537, 2541, 2638, 2642, 2646].getD c.val 0
  | .relinq _ => 2763
  | .bar2 _ => 2764
  | .dealloc _ => 2766
  | .exit _ => 9205

/-! ### Abstract state `V`, `D`, and `Start` -/

structure V where
  sc : SchedD := {}
  ta : Value := .pred false
  qd : Fin 8 → BitVec 64 := fun _ => 0
  ukw : BitVec 64 := 0
  s0 : BitVec 64 := 0
  s1 : BitVec 64 := 0
  s2 : BitVec 64 := 0
  s3 : BitVec 64 := 0
  s4 : BitVec 64 := 0
  s5 : BitVec 64 := 0
  s6 : BitVec 64 := 0
  s7 : BitVec 64 := 0
  s8 : BitVec 64 := 0
  s9 : BitVec 64 := 0
  s10 : BitVec 64 := 0
  s11 : BitVec 64 := 0
  s12 : BitVec 64 := 0
  s13 : BitVec 64 := 0
  trip : BitVec 64 := 0
  pp : BitVec 64 := 0
  accum : BitVec 64 := 0
  slot : BitVec 64 := 0
  kvp : BitVec 64 := 0
  ps : Nat := 0

structure D where
  site : Site
  v : V

/-- The startup states: `setmaxnreg`, TMEM allocation, lane-0 address write, and hand-off. -/
inductive Start where
  | set | alloc | wr | enter
  deriving DecidableEq

@[expose] def Start.pc : Start → Nat
  | .set => 1907
  | .alloc | .wr => 1909
  | .enter => 1910

@[expose] def Start.exit : Start → Option Unit
  | .enter => some ()
  | _ => none

@[expose] def blocks (p : Params) (L : Launch) (g : Nat) (v : V) : BitVec 64 :=
  min32 (ceil128 v.ukw)
    (ceil128 (add32 (add32 v.ukw (coords p L g v.sc).row) (sub32 v.sc.c0 v.sc.c1)))

abbrev slot1 (v : V) : BitVec 64 := sel (scmpi .eq .b (addi v.slot 1) 3) (i32 0) (addi v.slot 1)
abbrev kvp1 (v : V) : BitVec 64 :=
  xor32 v.kvp (sel (scmpi .eq .b (addi v.slot 1) 3) (i32 1) (i32 0))

abbrev slotAddr (L : Launch) (s : BitVec 64) : BitVec 64 := add32 (sbW L) (shl s 3)

abbrev slotDesc (L : Launch) (s : BitVec 64) (tag : Int) : BitVec 64 :=
  ori (andi (shru (addi (add32 (sbW L) (shl s 15)) 68608) 4) 16320) tag

@[expose] def qkStart (v : V) (b : Fin 4) : BitVec 64 := if b.val < 2 then v.s0 else v.s6
@[expose] def qkAcc (v : V) (b : Fin 4) : BitVec 64 := if b.val % 2 = 0 then v.s1 else v.s2
@[expose] def pvA (v : V) (b : Fin 4) : BitVec 64 := [v.s3, v.s7, v.s9, v.s12].getD b.val 0
@[expose] def pvB (v : V) (b : Fin 4) : BitVec 64 := if b.val < 2 then v.s4 else v.s10
@[expose] def pvAcc (v : V) (b : Fin 4) : BitVec 64 := [v.s5, v.s8, v.s11, v.s13].getD b.val 0

/-! ### Transitions -/

@[expose] def word32 (v : Value) (f : BitVec 64 → D) : Option (Option D) :=
  match v with
  | .bits 32 x => some (some (f x))
  | _ => some none

abbrev scAt (d : D) (s : Site) (f : SchedD → SchedD) : D := ⟨s, { d.v with sc := f d.v.sc }⟩

@[expose] def scanExit (p : Params) (late : Bool) (d : D) (gx cur : BitVec 64) : D :=
  if scmp .ge .s gx (batchOf p late) then { d with site := .relinq late }
  else scAt d (.vote late) fun c => { c with gx := gx, cur := cur }

@[expose] def loopHead (p : Params) (L : Launch) (g : Nat) (late : Bool) (d : D)
    (grp acc : BitVec 64) : D :=
  if scmp .ge .s (addi grp 31) (batchOf p late) then
    scanExit p late d (min32 (addi grp 31) (batchOf p late)) (addi (ctaW L g) 1)
  else if scmp .gt .s (reqOf L g grp) (batchOf p late) then
    scAt d (.down (loopOf late)) fun c => { c with grp := grp, acc := acc, w := i32 0 }
  else scAt d (.word (loopOf late)) fun c => { c with grp := grp, acc := acc }

@[expose] def afterTotal (p : Params) (L : Launch) (g : Nat) (k : Scan) (d : D)
    (x : BitVec 64) : D :=
  let d := scAt d d.site fun c => { c with tot := x }
  match k with
  | .first | .second =>
    if scmp .gt .s (mul32 x (headsW p)) (ctaW L g) then
      scanExit p (scanLate k) d (i32 0) (mul32 x (headsW p))
    else loopHead p L g (scanLate k) d (i32 0) (mul32 x (headsW p))
  | .loop | .loop2 =>
    if scmp .le .s (mad32 x (headsW p) d.v.sc.acc) (ctaW L g) then
      loopHead p L g (scanLate k) d (min32 (addi d.v.sc.grp 31) (batchOf p (scanLate k)))
        (mad32 x (headsW p) d.v.sc.acc)
    else scanExit p (scanLate k) d (min32 (addi d.v.sc.grp 31) (batchOf p (scanLate k)))
      (mad32 x (headsW p) d.v.sc.acc)

@[expose] def afterTiles (p : Params) (L : Launch) (g : Nat) (d : D) (x : BitVec 64) : Option D :=
  let d := scAt d d.site fun c => { c with nt := x }
  if divOk (coords p L g d.v.sc).n1 (coords p L g d.v.sc).d1 then
    if divOk (coords p L g d.v.sc).n2 (coords p L g d.v.sc).d2 then
      some (if scmp .lt .s (chosen d.v.sc) (paramW p.batch) then { d with site := .q0 }
        else { d with site := .relinq false })
    else none
  else none

@[expose] def passStart (p : Params) (L : Launch) (g : Nat) (late : Bool) (d : D) : D :=
  let k : Scan := if late then .second else .first
  if scmp .gt .s (laneW L g) (if late then paramW p.batch else BitVec.ofNat 64 p.batch) then
    scAt d (.down k) fun c => { c with w := i32 0 }
  else { d with site := .word k }

@[expose] def enterLoop (p : Params) (L : Launch) (g : Nat) (d : D) : D :=
  if scmpi .lt .s (blocks p L g d.v) 2 then
    ⟨.ce 7, { d.v with pp := i32 0, accum := i32 0, slot := i32 1, kvp := i32 0 }⟩
  else
    ⟨.wt 3, { d.v with
      trip := neg32 (blocks p L g d.v), pp := i32 0, accum := i32 0, slot := i32 1,
      kvp := i32 0 }⟩

@[expose] def loopEnd (d : D) : D :=
  let s := addi (slot1 d.v) 1
  let v := { d.v with
    slot := sel (scmpi .eq .b s 3) (i32 0) s,
    kvp := xor32 (kvp1 d.v) (sel (scmpi .eq .b s 3) (i32 1) (i32 0)), pp := xori d.v.pp 1,
    trip := addi d.v.trip 1, accum := i32 1 }
  if scmpi .ne .b (addi d.v.trip 1) (-1) then ⟨.wt 3, v⟩ else ⟨.ce 7, v⟩

@[expose] def setS (v : V) (x : BitVec 64) : Fin 14 → V
  | 0 => { v with s0 := x } | 1 => { v with s1 := x } | 2 => { v with s2 := x }
  | 3 => { v with s3 := x } | 4 => { v with s4 := x } | 5 => { v with s5 := x }
  | 6 => { v with s6 := x } | 7 => { v with s7 := x } | 8 => { v with s8 := x }
  | 9 => { v with s9 := x } | 10 => { v with s10 := x } | 11 => { v with s11 := x }
  | 12 => { v with s12 := x } | 13 => { v with s13 := x }

@[expose] def shNext : Fin 14 → Site
  | 0 => .sh 1 | 1 => .eq 0 | 2 => .eq 1 | 3 => .sh 4 | 4 => .sh 5 | 5 => .ep 0 | 6 => .eq 2
  | 7 => .sh 8 | 8 => .ep 1 | 9 => .sh 10 | 10 => .sh 11 | 11 => .ep 2 | 12 => .sh 13 | 13 => .ep 3

@[expose] def wtNext : Fin 10 → Site
  | 0 => .wt 1 | 1 => .sh 0 | 2 => .sh 2 | 3 => .wt 4 | 4 => .sh 3 | 5 => .sh 6 | 6 => .sh 7
  | 7 => .wt 8 | 8 => .sh 9 | 9 => .sh 12

@[expose] def qkDone : Fin 4 → Site
  | 0 => .ce 0 | 1 => .ce 1 | 2 => .ce 3 | 3 => .ce 5

@[expose] def pvDone : Fin 4 → Site
  | 0 => .wt 5 | 1 => .ce 4 | 2 => .wt 9 | 3 => .ce 9

@[expose] def qkOff (b : Fin 4) : Int := if b.val % 2 = 0 then -2048 else 2048

@[expose] def ceNext (p : Params) (L : Launch) (g : Nat) (d : D) : Fin 12 → D
  | 0 => { d with site := .wt 2 }
  | 1 => { d with site := .ce 2 }
  | 2 => enterLoop p L g d
  | 3 => { d with site := .wt 6 }
  | 4 => { d with site := .eq 3 }
  | 5 => { d with site := .ce 6 }
  | 6 => loopEnd d
  | 7 => { d with site := .ce 8 }
  | 8 => { d with site := .wt 7 }
  | 9 => { d with site := .ce 10 }
  | 10 => { d with site := .ce 11 }
  | 11 => passStart p L g true d

@[expose] def succ (p : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match d.site with
  | .bar1 => some (some { d with site := .ldAlloc })
  | .ldAlloc =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => some (some ⟨.bcast, { d.v with ta := v }⟩)
      | .error _ => none
    | _ => none
  | .bcast =>
    match e.kind with
    | .shfl _ _ _ _ v _ => word32 v fun x =>
      passStart p L g false ⟨.bcast, { d.v with qd := qinit x }⟩
    | _ => none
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
      some (some (if scmpi .eq .b d.v.sc.bal 0 then
          scAt d (.tiles late) fun c => { c with pv := i32 0 }
        else { d with site := .pre late }))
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
        if late then some (some (scAt d (.relinq true) fun c => c))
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
      | .ok v => word32 v fun x => ⟨.wt 0, { d.v with ukw := x }⟩
      | .error _ => none
    | _ => none
  | .wt k =>
    match e.kind with
    | .wait _ _ ok _ _ => some (some (if ok then { d with site := wtNext k } else d))
    | _ => none
  | .sh k =>
    match e.kind with
    | .shfl _ _ _ _ v _ => word32 v fun x => ⟨shNext k, { setS d.v x k with ps := d.v.ps + 1 }⟩
    | _ => none
  | .eq b =>
    match e.kind with
    | .elect _ _ ld =>
      let v := { d.v with qd := fun i => qstep (d.v.qd i) (qkOff b) }
      some (some ⟨if laneOf L g = ld then .qk b 0 else qkDone b, v⟩)
    | _ => none
  | .qk b j => some (some { d with site := if j.val = 7 then qkDone b else .qk b (j + 1) })
  | .ep b =>
    match e.kind with
    | .elect _ _ ld =>
      some (some { d with site := if laneOf L g = ld then .pv b 0 else .mw b false })
    | _ => none
  | .pv b j =>
    some (some { d with
      site := if j.val = 5 then .mw b true else if j.val = 7 then pvDone b else .pv b (j + 1) })
  | .mw b ld =>
    match e.kind with
    | .wait _ _ ok _ _ =>
      some (some (if ok then { d with site := if ld then .pv b 6 else pvDone b } else d))
    | _ => none
  | .ce c =>
    match e.kind with
    | .elect _ _ ld =>
      some (some (if laneOf L g = ld then { d with site := .cm c } else ceNext p L g d c))
    | _ => none
  | .cm c => some (some (ceNext p L g d c))
  | .relinq l => some (some { d with site := .bar2 l })
  | .bar2 l => some (some { d with site := .dealloc l })
  | .dealloc l => some (some { d with site := .exit l })
  | .exit _ => none

/-! ### Semantic register predicates (`AtD`) -/

/-- Launch/startup registers kept throughout the MMA warp. -/
@[expose] def StartRegs (p : Params) (L : Launch) (g : Nat) (t : TState) : Prop :=
  t.regs (dstRegAt 35) = some (b32 12) ∧
  t.regs (dstRegAt 174) = some (.bits 32 (ctaW L g)) ∧
  t.regs (dstRegAt 1901) = some (b32 (L.sharedBase + 68608)) ∧
  t.regs (dstRegAt 25) = some (b32 L.sharedBase) ∧
  t.regs (dstRegAt 102) = some (b32 (L.sharedBase + 144)) ∧
  t.regs (dstRegAt 12) = some (b64 p.cuQBase) ∧
  t.regs (dstRegAt 19) = some (b64 p.cuQBase) ∧
  t.regs (dstRegAt 13) = some (b64 p.usedKBase)

/-- Role registers initialized by `ldAlloc`/`bcast` and preserved through all subsequent sites. -/
@[expose] def PostBcastRegs (L : Launch) (g : Nat) (v : V) (t : TState) : Prop :=
  t.regs (dstRegAt 1911) = some v.ta ∧
  t.regs (dstRegAt 1934) = some (.bits 32 (laneW L g)) ∧
  t.regs (dstRegAt 1932) = some (w32 (i32 136316048)) ∧
  (∀ i : Fin 8, t.regs (dstRegAt (1917 + 2 * i.val)) = some (.bits 64 (v.qd i)))

/-- Lane predicates (`> 15`, `> 7`, `> 3`, `> 1`, `= 0`) anchored at 5 consecutive instructions. -/
@[expose] def LanePredsAt (L : Launch) (g pc0 : Nat) (t : TState) : Prop :=
  t.regs (dstRegAt pc0) = some (.pred (scmpi .gt .u (laneW L g) 15)) ∧
  t.regs (dstRegAt (pc0 + 1)) = some (.pred (scmpi .gt .u (laneW L g) 7)) ∧
  t.regs (dstRegAt (pc0 + 2)) = some (.pred (scmpi .gt .u (laneW L g) 3)) ∧
  t.regs (dstRegAt (pc0 + 3)) = some (.pred (scmpi .gt .u (laneW L g) 1)) ∧
  t.regs (dstRegAt (pc0 + 4)) = some (.pred (scmpi .eq .b (laneW L g) 0))

/-- Partial-sum registers at step `j` of an `up` scan (`j = 5` at `total`). -/
@[expose] def PartialsAt (L : Launch) (g : Nat) (c : SchedD) (p0 p1 p2 p3 p4 : Nat)
    (j : Nat) (t : TState) : Prop :=
  (j = 1 → t.regs (dstRegAt p0) = some (.bits 32 (partialAt L g c 1))) ∧
  (j = 2 → t.regs (dstRegAt p1) = some (.bits 32 (partialAt L g c 2))) ∧
  (j = 3 → t.regs (dstRegAt p2) = some (.bits 32 (partialAt L g c 3))) ∧
  (j = 4 → t.regs (dstRegAt p3) = some (.bits 32 (partialAt L g c 4))) ∧
  (j = 5 → t.regs (dstRegAt p4) = some (.bits 32 (prefixD L g c)))

/-- Scoped registers of QK block `b` at MMA `j`. -/
@[expose] def QkRegs (v : V) (b : Fin 4) (t : TState) : Prop :=
  let pc0 := Site.pc (.qk b 0)
  t.regs (guardRegAt pc0) = some (.pred true) ∧
  t.regs (mmaDAt pc0) = some (w32 (qkAcc v b)) ∧
  (∀ k : Fin 8, t.regs (mmaBAt (Site.pc (.qk b k))) = some (desc (qlo (qkStart v b) k)))

/-- Scoped registers of PV block `b` at MMA `j` (`j = 5` at `mw b ld`), with election flag `ld`. -/
@[expose] def PvRegs (v : V) (b : Fin 4) (j : Nat) (ld : Bool) (t : TState) : Prop :=
  let pc0 := Site.pc (.pv b 0)
  let ep0 := Site.pc (.ep b)
  t.regs (guardRegAt pc0) = some (.pred ld) ∧
  t.regs (mmaEnAt pc0) = some (.pred (scmpi .ne .b v.accum 0)) ∧
  t.regs (mmaIdescAt pc0) = some (w32 (i32 136381584)) ∧
  t.regs (mmaDAt pc0) = some (w32 (pvAcc v b)) ∧
  t.regs (mmaATmemAt pc0) = some (w32 (pvA v b)) ∧
  t.regs (dstRegAt (ep0 + 4)) = some (w32 (pvB v b)) ∧
  (0 < j → t.regs (dstRegAt (pc0 + 1)) = some (w32 (pvlo (pvB v b) j))) ∧
  t.regs (dstRegAt (ep0 + 5)) = some (w32 dhi) ∧
  t.regs (mmaBAt pc0) = some (desc (pvlo (pvB v b) j))

/-- Registers live during the first scan (`word/down/up/total .first`). -/
@[expose] def FirstScanRegs (p : Params) (L : Launch) (g : Nat) (c : SchedD)
    (s : Site) (t : TState) : Prop :=
  t.regs (dstRegAt 1906) = some (b32 p.batch) ∧
  match s with
  | .word .first => t.regs (dstRegAt 1939) = some (addrU p.cuQBase (laneW L g))
  | .down .first => t.regs (dstRegAt 1940) = some (.bits 32 c.w)
  | .up .first j =>
    t.regs (dstRegAt 1947) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstRegAt 1959) = some (.bits 32 (headsW p)) ∧
    t.regs (dstRegAt 1946) = some (.bits 32 c.tl) ∧
    PartialsAt L g c 1963 1967 1971 1975 1979 j.val t
  | .total .first =>
    t.regs (dstRegAt 1947) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstRegAt 1959) = some (.bits 32 (headsW p)) ∧
    t.regs (dstRegAt 1946) = some (.bits 32 c.tl) ∧
    t.regs (dstRegAt 1979) = some (.bits 32 (prefixD L g c))
  | _ => True

/-- Registers live during the first-pass loop scan (`word/down/up/total .loop`). -/
@[expose] def LoopScanRegs (p : Params) (L : Launch) (g : Nat) (c : SchedD)
    (s : Site) (t : TState) : Prop :=
  t.regs (dstRegAt 1906) = some (b32 p.batch) ∧
  t.regs (dstRegAt 1947) = some (.pred (skipFirst p L g)) ∧
  t.regs (dstRegAt 1959) = some (.bits 32 (headsW p)) ∧
  t.regs (dstRegAt 1985) = some (.bits 32 (addi (ctaW L g) 1)) ∧
  t.regs (dstRegAt 1993) = some (.bits 32 (reqOf L g c.grp)) ∧
  t.regs (dstRegAt 1987) = some (.bits 32 c.acc) ∧
  t.regs (dstRegAt 1983) = some (.bits 32 (min32 (addi c.grp 31) (batchOf p false))) ∧
  match s with
  | .word .loop => t.regs (dstRegAt 1998) = some (addrS p.cuQBase (reqOf L g c.grp))
  | .down .loop =>
    t.regs (dstRegAt 1999) = some (.bits 32 c.w) ∧
    t.regs (dstRegAt 2000) = some (.pred (scmpi .eq .b (laneW L g) 31))
  | .up .loop j =>
    t.regs (dstRegAt 1946) = some (.bits 32 c.tl) ∧
    LanePredsAt L g 2017 t ∧
    PartialsAt L g c 2024 2027 2030 2033 2036 j.val t
  | .total .loop =>
    t.regs (dstRegAt 1946) = some (.bits 32 c.tl) ∧
    t.regs (dstRegAt 2036) = some (.bits 32 (prefixD L g c))
  | _ => True

/-- Registers live during the second-pass initial scan (`word/down/up/total .second`). -/
@[expose] def SecondScanRegs (p : Params) (L : Launch) (g : Nat) (c : SchedD)
    (s : Site) (t : TState) : Prop :=
  t.regs (dstRegAt 1947) = some (.pred (skipFirst p L g)) ∧
  t.regs (dstRegAt 1959) = some (.bits 32 (headsW p)) ∧
  t.regs (dstRegAt 2647) = some (.bits 32 (paramW p.batch)) ∧
  match s with
  | .word .second => t.regs (dstRegAt 2652) = some (addrU p.cuQBase (laneW L g))
  | .down .second => t.regs (dstRegAt 2653) = some (.bits 32 c.w)
  | .up .second j =>
    t.regs (dstRegAt 2656) = some (.bits 32 c.tl) ∧
    LanePredsAt L g 2668 t ∧
    PartialsAt L g c 2675 2678 2681 2684 2687 j.val t
  | .total .second =>
    t.regs (dstRegAt 2656) = some (.bits 32 c.tl) ∧
    t.regs (dstRegAt 2687) = some (.bits 32 (prefixD L g c))
  | _ => True

/-- Registers live during the second-pass loop scan (`word/down/up/total .loop2`). -/
@[expose] def Loop2ScanRegs (p : Params) (L : Launch) (g : Nat) (c : SchedD)
    (s : Site) (t : TState) : Prop :=
  t.regs (dstRegAt 1947) = some (.pred (skipFirst p L g)) ∧
  t.regs (dstRegAt 1959) = some (.bits 32 (headsW p)) ∧
  t.regs (dstRegAt 2647) = some (.bits 32 (paramW p.batch)) ∧
  t.regs (dstRegAt 2693) = some (.bits 32 (addi (ctaW L g) 1)) ∧
  t.regs (dstRegAt 2701) = some (.bits 32 (reqOf L g c.grp)) ∧
  t.regs (dstRegAt 2695) = some (.bits 32 c.acc) ∧
  t.regs (dstRegAt 2691) = some (.bits 32 (min32 (addi c.grp 31) (batchOf p true))) ∧
  match s with
  | .word .loop2 => t.regs (dstRegAt 2706) = some (addrS p.cuQBase (reqOf L g c.grp))
  | .down .loop2 =>
    t.regs (dstRegAt 2707) = some (.bits 32 c.w) ∧
    t.regs (dstRegAt 2708) = some (.pred (scmpi .eq .b (laneW L g) 31))
  | .up .loop2 j =>
    t.regs (dstRegAt 2656) = some (.bits 32 c.tl) ∧
    LanePredsAt L g 2725 t ∧
    PartialsAt L g c 2732 2735 2738 2741 2744 j.val t
  | .total .loop2 =>
    t.regs (dstRegAt 2656) = some (.bits 32 c.tl) ∧
    t.regs (dstRegAt 2744) = some (.bits 32 (prefixD L g c))
  | _ => True

/-- Registers live during first-pass selection (`vote/pre/tiles false`). -/
@[expose] def Select1Regs (p : Params) (L : Launch) (g : Nat) (c : SchedD)
    (s : Site) (t : TState) : Prop :=
  let r126 := sub32 c.cur (mul32 c.tot (headsW p))
  t.regs (dstRegAt 1947) = some (.pred (skipFirst p L g)) ∧
  t.regs (dstRegAt 1959) = some (.bits 32 (headsW p)) ∧
  t.regs (dstRegAt 2047) = some (.bits 32 r126) ∧
  t.regs (dstRegAt 1946) = some (.bits 32 c.tl) ∧
  t.regs (dstRegAt 1979) = some (.bits 32 (prefixD L g c)) ∧
  match s with
  | .vote false =>
    t.regs (dstRegAt 1983) = some (.bits 32 c.gx) ∧
    t.regs (dstRegAt 2049) = some (.pred (votePred p L g c))
  | .pre false =>
    t.regs (dstRegAt 2051) = some (.bits 32 (popc c.bal)) ∧
    t.regs (dstRegAt 2056) = some (.bits 32 (addi (popc c.bal) (-1))) ∧
    t.regs (dstRegAt 2052) = some (.bits 32 (chosen c))
  | .tiles false =>
    t.regs (dstRegAt 2051) = some (.bits 32 (popc c.bal)) ∧
    t.regs (dstRegAt 2052) = some (.bits 32 (chosen c)) ∧
    t.regs (dstRegAt 2054) = some (.bits 32 c.pv) ∧
    t.regs (dstRegAt 2060) = some (.bits 32 (paramW p.batch)) ∧
    t.regs (dstRegAt 2059) = some (.bits 32 (paramW 800))
  | _ => True

/-- Registers live during second-pass selection (`vote/pre/tiles true`). -/
@[expose] def Select2Regs (p : Params) (L : Launch) (g : Nat) (c : SchedD)
    (s : Site) (t : TState) : Prop :=
  t.regs (dstRegAt 2656) = some (.bits 32 c.tl) ∧
  t.regs (dstRegAt 2687) = some (.bits 32 (prefixD L g c)) ∧
  match s with
  | .vote true => t.regs (dstRegAt 2755) = some (.pred (votePred p L g c))
  | .pre true =>
    t.regs (dstRegAt 2757) = some (.bits 32 (popc c.bal)) ∧
    t.regs (dstRegAt 2760) = some (.bits 32 (addi (popc c.bal) (-1)))
  | .tiles true => t.regs (dstRegAt 2757) = some (.bits 32 (popc c.bal))
  | _ => True

/-- Loop-invariant registers of the MMA pipeline body (`wt 3 .. cm 6`). -/
@[expose] def PipeLoopInv (p : Params) (L : Launch) (g : Nat) (v : V) (t : TState) : Prop :=
  t.regs (dstRegAt 1947) = some (.pred (skipFirst p L g)) ∧
  t.regs (dstRegAt 1959) = some (.bits 32 (headsW p)) ∧
  t.regs (dstRegAt 2109) = some (sbi L 80) ∧
  t.regs (dstRegAt 2275) = some (sbi L 96) ∧
  t.regs (dstRegAt 2276) = some (sbi L 112) ∧
  t.regs (dstRegAt 2277) = some (sbi L 104) ∧
  t.regs (dstRegAt 2278) = some (sbi L 120) ∧
  t.regs (dstRegAt 2285) = some (sbi L 88) ∧
  t.regs (dstRegAt 2286) = some (w32 v.trip) ∧
  t.regs (dstRegAt 2281) = some (w32 v.pp) ∧
  t.regs (dstRegAt 2282) = some (w32 v.accum) ∧
  t.regs (dstRegAt 2280) = some (w32 v.slot) ∧
  t.regs (dstRegAt 2283) = some (w32 v.kvp) ∧
  t.regs (dstRegAt 2292) = some (w32 (slotAddr L v.slot)) ∧
  t.regs (dstRegAt 2293) = some (w32 (addi (slotAddr L v.slot) 32)) ∧
  t.regs (dstRegAt 2152) = some (w32 v.s1) ∧
  t.regs (dstRegAt 2214) = some (w32 v.s2)

/-- Loop-invariant registers of the MMA pipeline tail (`ce 7 .. cm 11`). -/
@[expose] def PipeTailInv (p : Params) (L : Launch) (g : Nat) (v : V) (t : TState) : Prop :=
  t.regs (dstRegAt 1947) = some (.pred (skipFirst p L g)) ∧
  t.regs (dstRegAt 1959) = some (.bits 32 (headsW p)) ∧
  t.regs (dstRegAt 2275) = some (sbi L 96) ∧
  t.regs (dstRegAt 2276) = some (sbi L 112) ∧
  t.regs (dstRegAt 2277) = some (sbi L 104) ∧
  t.regs (dstRegAt 2278) = some (sbi L 120) ∧
  t.regs (dstRegAt 2281) = some (w32 v.pp) ∧
  t.regs (dstRegAt 2282) = some (w32 v.accum) ∧
  t.regs (dstRegAt 2280) = some (w32 v.slot) ∧
  t.regs (dstRegAt 2283) = some (w32 v.kvp)

/-- Registers live at each MMA pipeline site. -/
@[expose] def PipeRegs (p : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  let v := d.v
  let preBase : Prop :=
    t.regs (dstRegAt 1947) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstRegAt 1959) = some (.bits 32 (headsW p)) ∧
    t.regs (dstRegAt 2109) = some (sbi L 80) ∧
    t.regs (dstRegAt 2139) = some (.bits 32 (blocks p L g v)) ∧
    t.regs (dstRegAt 2106) = some (sbi L 8)
  match d.site with
  | .wt 0 => preBase ∧ t.regs (dstRegAt 2140) = some (w32 (i32 0))
  | .wt 1 => preBase ∧ t.regs (dstRegAt 2140) = some (w32 (i32 0)) ∧
      t.regs (dstRegAt 2144) = some (sbi L 32)
  | .sh 0 => preBase ∧ t.regs (dstRegAt 2140) = some (w32 (i32 0)) ∧
      t.regs (dstRegAt 2150) =
        some (w32 (ori (andi (shru (BitVec.ofNat 64 (L.sharedBase + 68608)) 4) 16320) 65536))
  | .sh 1 => preBase ∧ t.regs (dstRegAt 2140) = some (w32 (i32 0)) ∧
      t.regs (dstRegAt 2151) = some (w32 v.s0)
  | .eq 0 => preBase ∧ t.regs (dstRegAt 2140) = some (w32 (i32 0)) ∧
      t.regs (dstRegAt 2151) = some (w32 v.s0) ∧
      t.regs (dstRegAt 2152) = some (w32 v.s1)
  | .qk 0 _ => preBase ∧ t.regs (dstRegAt 2151) = some (w32 v.s0) ∧
      t.regs (dstRegAt 2152) = some (w32 v.s1) ∧ QkRegs v 0 t
  | .ce 0 | .cm 0 => preBase ∧ t.regs (dstRegAt 2151) = some (w32 v.s0) ∧
      t.regs (dstRegAt 2152) = some (w32 v.s1)
  | .wt 2 => preBase ∧ t.regs (dstRegAt 2151) = some (w32 v.s0) ∧
      t.regs (dstRegAt 2152) = some (w32 v.s1) ∧
      t.regs (dstRegAt 2209) = some (w32 (i32 0))
  | .sh 2 => preBase ∧ t.regs (dstRegAt 2151) = some (w32 v.s0) ∧
      t.regs (dstRegAt 2152) = some (w32 v.s1) ∧
      t.regs (dstRegAt 2209) = some (w32 (i32 0)) ∧
      t.regs (dstRegAt 2213) = some (w32 (i32 128))
  | .eq 1 => preBase ∧ t.regs (dstRegAt 2151) = some (w32 v.s0) ∧
      t.regs (dstRegAt 2152) = some (w32 v.s1) ∧
      t.regs (dstRegAt 2209) = some (w32 (i32 0)) ∧
      t.regs (dstRegAt 2214) = some (w32 v.s2)
  | .qk 1 _ => preBase ∧ t.regs (dstRegAt 2152) = some (w32 v.s1) ∧
      t.regs (dstRegAt 2214) = some (w32 v.s2) ∧ QkRegs v 1 t
  | .ce 1 | .cm 1 | .ce 2 | .cm 2 => preBase ∧ t.regs (dstRegAt 2152) = some (w32 v.s1) ∧
      t.regs (dstRegAt 2214) = some (w32 v.s2)
  | .wt 3 | .wt 4 => PipeLoopInv p L g v t
  | .sh 3 => PipeLoopInv p L g v t ∧
      t.regs (dstRegAt 2306) = some (w32 (i32 64)) ∧
      t.regs (dstRegAt 2305) = some (w32 (slotDesc L v.slot 67108864))
  | .sh 4 => PipeLoopInv p L g v t ∧
      t.regs (dstRegAt 2305) = some (w32 (slotDesc L v.slot 67108864)) ∧
      t.regs (dstRegAt 2307) = some (w32 v.s3)
  | .sh 5 => PipeLoopInv p L g v t ∧
      t.regs (dstRegAt 2307) = some (w32 v.s3) ∧
      t.regs (dstRegAt 2308) = some (w32 v.s4) ∧
      t.regs (dstRegAt 2309) = some (w32 (i32 256))
  | .ep 0 => PipeLoopInv p L g v t ∧
      t.regs (dstRegAt 2307) = some (w32 v.s3) ∧
      t.regs (dstRegAt 2308) = some (w32 v.s4) ∧
      t.regs (dstRegAt 2310) = some (w32 v.s5)
  | .pv 0 j => PipeLoopInv p L g v t ∧
      t.regs (dstRegAt 2308) = some (w32 v.s4) ∧ PvRegs v 0 j.val true t
  | .mw 0 ld => PipeLoopInv p L g v t ∧
      t.regs (dstRegAt 2308) = some (w32 v.s4) ∧ PvRegs v 0 5 ld t
  | .wt 5 => PipeLoopInv p L g v t ∧
      t.regs (dstRegAt 2308) = some (w32 v.s4) ∧
      t.regs (dstRegAt 2346) = some (w32 (slot1 v)) ∧
      t.regs (dstRegAt 2348) = some (w32 (kvp1 v)) ∧
      t.regs (dstRegAt 2350) = some (w32 (slotAddr L (slot1 v))) ∧
      t.regs (dstRegAt 2351) = some (w32 (addi (slotAddr L (slot1 v)) 32))
  | .sh 6 => PipeLoopInv p L g v t ∧
      t.regs (dstRegAt 2308) = some (w32 v.s4) ∧
      t.regs (dstRegAt 2346) = some (w32 (slot1 v)) ∧
      t.regs (dstRegAt 2348) = some (w32 (kvp1 v)) ∧
      t.regs (dstRegAt 2350) = some (w32 (slotAddr L (slot1 v))) ∧
      t.regs (dstRegAt 2360) = some (w32 (slotDesc L (slot1 v) 65536))
  | .eq 2 => PipeLoopInv p L g v t ∧
      t.regs (dstRegAt 2308) = some (w32 v.s4) ∧
      t.regs (dstRegAt 2346) = some (w32 (slot1 v)) ∧
      t.regs (dstRegAt 2348) = some (w32 (kvp1 v)) ∧
      t.regs (dstRegAt 2350) = some (w32 (slotAddr L (slot1 v))) ∧
      t.regs (dstRegAt 2361) = some (w32 v.s6) ∧
      t.regs (dstRegAt 2362) = some (w32 (i32 0))
  | .qk 2 _ => PipeLoopInv p L g v t ∧
      t.regs (dstRegAt 2308) = some (w32 v.s4) ∧
      t.regs (dstRegAt 2346) = some (w32 (slot1 v)) ∧
      t.regs (dstRegAt 2348) = some (w32 (kvp1 v)) ∧
      t.regs (dstRegAt 2350) = some (w32 (slotAddr L (slot1 v))) ∧
      t.regs (dstRegAt 2361) = some (w32 v.s6) ∧ QkRegs v 2 t
  | .ce 3 | .cm 3 | .wt 6 => PipeLoopInv p L g v t ∧
      t.regs (dstRegAt 2308) = some (w32 v.s4) ∧
      t.regs (dstRegAt 2346) = some (w32 (slot1 v)) ∧
      t.regs (dstRegAt 2348) = some (w32 (kvp1 v)) ∧
      t.regs (dstRegAt 2350) = some (w32 (slotAddr L (slot1 v))) ∧
      t.regs (dstRegAt 2361) = some (w32 v.s6)
  | .sh 7 => PipeLoopInv p L g v t ∧
      t.regs (dstRegAt 2346) = some (w32 (slot1 v)) ∧
      t.regs (dstRegAt 2348) = some (w32 (kvp1 v)) ∧
      t.regs (dstRegAt 2350) = some (w32 (slotAddr L (slot1 v))) ∧
      t.regs (dstRegAt 2361) = some (w32 v.s6) ∧
      t.regs (dstRegAt 2308) = some (w32 v.s4) ∧
      t.regs (dstRegAt 2422) = some (w32 (i32 192))
  | .sh 8 => PipeLoopInv p L g v t ∧
      t.regs (dstRegAt 2346) = some (w32 (slot1 v)) ∧
      t.regs (dstRegAt 2348) = some (w32 (kvp1 v)) ∧
      t.regs (dstRegAt 2350) = some (w32 (slotAddr L (slot1 v))) ∧
      t.regs (dstRegAt 2361) = some (w32 v.s6) ∧
      t.regs (dstRegAt 2308) = some (w32 v.s4) ∧
      t.regs (dstRegAt 2423) = some (w32 v.s7) ∧
      t.regs (dstRegAt 2424) = some (w32 (i32 384))
  | .ep 1 => PipeLoopInv p L g v t ∧
      t.regs (dstRegAt 2346) = some (w32 (slot1 v)) ∧
      t.regs (dstRegAt 2348) = some (w32 (kvp1 v)) ∧
      t.regs (dstRegAt 2350) = some (w32 (slotAddr L (slot1 v))) ∧
      t.regs (dstRegAt 2361) = some (w32 v.s6) ∧
      t.regs (dstRegAt 2308) = some (w32 v.s4) ∧
      t.regs (dstRegAt 2423) = some (w32 v.s7) ∧
      t.regs (dstRegAt 2425) = some (w32 v.s8)
  | .pv 1 j => PipeLoopInv p L g v t ∧
      t.regs (dstRegAt 2346) = some (w32 (slot1 v)) ∧
      t.regs (dstRegAt 2348) = some (w32 (kvp1 v)) ∧
      t.regs (dstRegAt 2350) = some (w32 (slotAddr L (slot1 v))) ∧
      t.regs (dstRegAt 2361) = some (w32 v.s6) ∧ PvRegs v 1 j.val true t
  | .mw 1 ld => PipeLoopInv p L g v t ∧
      t.regs (dstRegAt 2346) = some (w32 (slot1 v)) ∧
      t.regs (dstRegAt 2348) = some (w32 (kvp1 v)) ∧
      t.regs (dstRegAt 2350) = some (w32 (slotAddr L (slot1 v))) ∧
      t.regs (dstRegAt 2361) = some (w32 v.s6) ∧ PvRegs v 1 5 ld t
  | .ce 4 | .cm 4 => PipeLoopInv p L g v t ∧
      t.regs (dstRegAt 2346) = some (w32 (slot1 v)) ∧
      t.regs (dstRegAt 2348) = some (w32 (kvp1 v)) ∧
      t.regs (dstRegAt 2350) = some (w32 (slotAddr L (slot1 v))) ∧
      t.regs (dstRegAt 2361) = some (w32 v.s6)
  | .eq 3 => PipeLoopInv p L g v t ∧
      t.regs (dstRegAt 2346) = some (w32 (slot1 v)) ∧
      t.regs (dstRegAt 2348) = some (w32 (kvp1 v)) ∧
      t.regs (dstRegAt 2350) = some (w32 (slotAddr L (slot1 v))) ∧
      t.regs (dstRegAt 2361) = some (w32 v.s6) ∧
      t.regs (dstRegAt 2463) = some (w32 (i32 0))
  | .qk 3 _ => PipeLoopInv p L g v t ∧
      t.regs (dstRegAt 2346) = some (w32 (slot1 v)) ∧
      t.regs (dstRegAt 2348) = some (w32 (kvp1 v)) ∧
      t.regs (dstRegAt 2350) = some (w32 (slotAddr L (slot1 v))) ∧ QkRegs v 3 t
  | .ce 5 | .cm 5 | .ce 6 | .cm 6 => PipeLoopInv p L g v t ∧
      t.regs (dstRegAt 2346) = some (w32 (slot1 v)) ∧
      t.regs (dstRegAt 2348) = some (w32 (kvp1 v)) ∧
      t.regs (dstRegAt 2350) = some (w32 (slotAddr L (slot1 v)))
  | .ce 7 | .cm 7 | .ce 8 | .cm 8 => PipeTailInv p L g v t
  | .wt 7 | .wt 8 => PipeTailInv p L g v t ∧
      t.regs (dstRegAt 2543) = some (w32 (slotAddr L v.slot)) ∧
      t.regs (dstRegAt 2544) = some (w32 (addi (slotAddr L v.slot) 32))
  | .sh 9 => PipeTailInv p L g v t ∧
      t.regs (dstRegAt 2543) = some (w32 (slotAddr L v.slot)) ∧
      t.regs (dstRegAt 2557) = some (w32 (i32 64)) ∧
      t.regs (dstRegAt 2556) = some (w32 (slotDesc L v.slot 67108864))
  | .sh 10 => PipeTailInv p L g v t ∧
      t.regs (dstRegAt 2543) = some (w32 (slotAddr L v.slot)) ∧
      t.regs (dstRegAt 2556) = some (w32 (slotDesc L v.slot 67108864)) ∧
      t.regs (dstRegAt 2558) = some (w32 v.s9)
  | .sh 11 => PipeTailInv p L g v t ∧
      t.regs (dstRegAt 2543) = some (w32 (slotAddr L v.slot)) ∧
      t.regs (dstRegAt 2558) = some (w32 v.s9) ∧
      t.regs (dstRegAt 2559) = some (w32 v.s10) ∧
      t.regs (dstRegAt 2560) = some (w32 (i32 256))
  | .ep 2 => PipeTailInv p L g v t ∧
      t.regs (dstRegAt 2543) = some (w32 (slotAddr L v.slot)) ∧
      t.regs (dstRegAt 2558) = some (w32 v.s9) ∧
      t.regs (dstRegAt 2559) = some (w32 v.s10) ∧
      t.regs (dstRegAt 2561) = some (w32 v.s11)
  | .pv 2 j => PipeTailInv p L g v t ∧
      t.regs (dstRegAt 2543) = some (w32 (slotAddr L v.slot)) ∧
      t.regs (dstRegAt 2559) = some (w32 v.s10) ∧ PvRegs v 2 j.val true t
  | .mw 2 ld => PipeTailInv p L g v t ∧
      t.regs (dstRegAt 2543) = some (w32 (slotAddr L v.slot)) ∧
      t.regs (dstRegAt 2559) = some (w32 v.s10) ∧ PvRegs v 2 5 ld t
  | .wt 9 => PipeTailInv p L g v t ∧
      t.regs (dstRegAt 2543) = some (w32 (slotAddr L v.slot)) ∧
      t.regs (dstRegAt 2559) = some (w32 v.s10)
  | .sh 12 => PipeTailInv p L g v t ∧
      t.regs (dstRegAt 2543) = some (w32 (slotAddr L v.slot)) ∧
      t.regs (dstRegAt 2559) = some (w32 v.s10) ∧
      t.regs (dstRegAt 2598) = some (w32 (i32 192))
  | .sh 13 => PipeTailInv p L g v t ∧
      t.regs (dstRegAt 2543) = some (w32 (slotAddr L v.slot)) ∧
      t.regs (dstRegAt 2559) = some (w32 v.s10) ∧
      t.regs (dstRegAt 2599) = some (w32 v.s12) ∧
      t.regs (dstRegAt 2600) = some (w32 (i32 384))
  | .ep 3 => PipeTailInv p L g v t ∧
      t.regs (dstRegAt 2543) = some (w32 (slotAddr L v.slot)) ∧
      t.regs (dstRegAt 2559) = some (w32 v.s10) ∧
      t.regs (dstRegAt 2599) = some (w32 v.s12) ∧
      t.regs (dstRegAt 2601) = some (w32 v.s13)
  | .pv 3 j => PipeTailInv p L g v t ∧
      t.regs (dstRegAt 2543) = some (w32 (slotAddr L v.slot)) ∧ PvRegs v 3 j.val true t
  | .mw 3 ld => PipeTailInv p L g v t ∧
      t.regs (dstRegAt 2543) = some (w32 (slotAddr L v.slot)) ∧ PvRegs v 3 5 ld t
  | .ce 9 | .cm 9 => PipeTailInv p L g v t ∧
      t.regs (dstRegAt 2543) = some (w32 (slotAddr L v.slot))
  | .ce 10 | .cm 10 | .ce 11 | .cm 11 =>
      t.regs (dstRegAt 1947) = some (.pred (skipFirst p L g)) ∧
      t.regs (dstRegAt 1959) = some (.bits 32 (headsW p))
  | _ => True

/-- Site-specific register invariant of the MMA warp (semantic anchors only). -/
@[expose] def SiteRegs (p : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  match d.site with
  | .bar1 | .ldAlloc => t.regs (dstRegAt 1906) = some (b32 p.batch)
  | .bcast =>
    t.regs (dstRegAt 1906) = some (b32 p.batch) ∧
    t.regs (dstRegAt 1911) = some d.v.ta ∧
    t.regs (dstRegAt 1915) =
      some (w32 (ori (andi (shru (addi (sbW L) 35840) 4) 16320) 65536))
  | .word .first | .down .first | .up .first _ | .total .first =>
    PostBcastRegs L g d.v t ∧ FirstScanRegs p L g d.v.sc d.site t
  | .word .loop | .down .loop | .up .loop _ | .total .loop =>
    PostBcastRegs L g d.v t ∧ LoopScanRegs p L g d.v.sc d.site t
  | .word .second | .down .second | .up .second _ | .total .second =>
    PostBcastRegs L g d.v t ∧ SecondScanRegs p L g d.v.sc d.site t
  | .word .loop2 | .down .loop2 | .up .loop2 _ | .total .loop2 =>
    PostBcastRegs L g d.v t ∧ Loop2ScanRegs p L g d.v.sc d.site t
  | .vote false | .pre false | .tiles false =>
    PostBcastRegs L g d.v t ∧ Select1Regs p L g d.v.sc d.site t
  | .vote true | .pre true | .tiles true =>
    PostBcastRegs L g d.v t ∧ Select2Regs p L g d.v.sc d.site t
  | .q0 =>
    PostBcastRegs L g d.v t ∧
    t.regs (dstRegAt 1947) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstRegAt 1959) = some (.bits 32 (headsW p)) ∧
    t.regs (dstRegAt 2109) = some (sbi L 80) ∧
    t.regs (dstRegAt 2106) = some (sbi L 8) ∧
    t.regs (dstRegAt 2105) = some (.bits 32 (coords p L g d.v.sc).row) ∧
    t.regs (dstRegAt 2110) = some (wideS (chosen d.v.sc)) ∧
    t.regs (dstRegAt 2111) = some (addrS p.cuQBase (chosen d.v.sc))
  | .q1 =>
    PostBcastRegs L g d.v t ∧
    t.regs (dstRegAt 1947) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstRegAt 1959) = some (.bits 32 (headsW p)) ∧
    t.regs (dstRegAt 2109) = some (sbi L 80) ∧
    t.regs (dstRegAt 2106) = some (sbi L 8) ∧
    t.regs (dstRegAt 2105) = some (.bits 32 (coords p L g d.v.sc).row) ∧
    t.regs (dstRegAt 2110) = some (wideS (chosen d.v.sc)) ∧
    t.regs (dstRegAt 2111) = some (addrS p.cuQBase (chosen d.v.sc)) ∧
    t.regs (dstRegAt 2112) = some (.bits 32 d.v.sc.c0)
  | .uk =>
    PostBcastRegs L g d.v t ∧
    t.regs (dstRegAt 1947) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstRegAt 1959) = some (.bits 32 (headsW p)) ∧
    t.regs (dstRegAt 2109) = some (sbi L 80) ∧
    t.regs (dstRegAt 2106) = some (sbi L 8) ∧
    t.regs (dstRegAt 2105) = some (.bits 32 (coords p L g d.v.sc).row) ∧
    t.regs (dstRegAt 2114) = some (.bits 32 (sub32 d.v.sc.c0 d.v.sc.c1)) ∧
    t.regs (dstRegAt 2115) = some (addrS p.usedKBase (chosen d.v.sc))
  | .relinq _ | .bar2 _ => t.regs (dstRegAt 1911) = some d.v.ta
  | .dealloc _ =>
    t.regs (dstRegAt 1911) = some d.v.ta ∧ t.regs (dstRegAt 2765) = some (w32 (i32 512))
  | .exit _ => True
  | _ => PostBcastRegs L g d.v t ∧ PipeRegs p L g d t

/-- Concrete state predicate of the main MMA site machine. -/
@[expose] def AtD (p : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = d.site.pc ∧ t.fault = none ∧ t.sub = 0 ∧ t.acc = [] ∧
  StartRegs p L g t ∧ SiteRegs p L g d t

/-- Guard condition for each MMA site: only `qk` and `pv` MMAs are guarded (by their election
predicate, which holds `true` in `AtD`). -/
@[expose] def guardOk (d : D) (gd : Option (Nat × Bool)) : Prop :=
  match d.site with
  | .qk b _ => gd = some (guardRegAt (Site.pc (.qk b 0)), false)
  | .pv b _ => gd = some (guardRegAt (Site.pc (.pv b 0)), false)
  | _ => gd = none

theorem guardOk_sound {p : Params} {L : Launch} {g : Nat} {d : D} {t : TState}
    {gd : Option (Nat × Bool)} (h : AtD p L g d t) (hg : guardOk d gd) :
    guardHolds t gd = .ok true := by
  cases hs : d.site with
  | qk b j =>
    simp only [guardOk, hs] at hg; subst hg
    have hreg := h.2.2.2.2.2; simp only [SiteRegs, hs, PipeRegs] at hreg
    have hq : t.regs (guardRegAt (Site.pc (.qk b 0))) = some (.pred true) := by
      fin_cases b
      · exact hreg.2.2.2.2.1
      · exact hreg.2.2.2.2.1
      · exact hreg.2.2.2.2.2.2.2.1
      · exact hreg.2.2.2.2.2.1
    simp [guardHolds, readReg, hq, bind, Except.bind, pure, Except.pure]
  | pv b j =>
    simp only [guardOk, hs] at hg; subst hg
    have hreg := h.2.2.2.2.2; simp only [SiteRegs, hs, PipeRegs] at hreg
    have hpv : t.regs (guardRegAt (Site.pc (.pv b 0))) = some (.pred true) := by
      fin_cases b
      · exact hreg.2.2.2.1
      · exact hreg.2.2.2.2.2.2.1
      · exact hreg.2.2.2.2.1
      · exact hreg.2.2.2.1
    simp [guardHolds, readReg, hpv, bind, Except.bind, pure, Except.pure]
  | _ => simp only [guardOk, hs] at hg; subst hg; rfl

/-- The main MMA warp as a Pure-PCC v5.3 `SiteMachine .deferred`. -/
@[expose, reducible]
def code (p : Params) (L : Launch) (g : Nat) : SiteMachine .deferred kernel Assumptions.all L g
    where
  D := D
  init := ⟨.bar1, {}⟩
  pc := (·.site.pc)
  AtD := AtD p L g
  atD_pc h := h.1
  atD_fault h := h.2.1
  guardOk := guardOk
  guardOk_sound := guardOk_sound
  inv _ := True
  next := succ p L g

/-- Concrete state predicate of the MMA startup machine (`set` -> `alloc` -> `wr` -> `enter`). -/
@[expose] def Start.AtD (p : Params) (L : Launch) (g : Nat) (s : Start) (t : TState) : Prop :=
  t.pc = s.pc ∧ t.fault = none ∧ t.sub = (if s = .wr then 1 else 0) ∧ t.acc = [] ∧
  StartRegs p L g t ∧ t.regs (dstRegAt 1906) = some (b32 p.batch) ∧
  (s = .alloc ∨ s = .wr → t.regs (dstRegAt 1908) = some (w32 (i32 512)))

/-- The MMA startup machine (pcs 1907..1910). -/
@[expose, reducible]
def S (p : Params) (L : Launch) (g : Nat) : SiteMachine .deferred kernel Assumptions.all L g where
  D := Start
  init := .set
  pc := Start.pc
  sub := fun | .wr => 1 | _ => 0
  AtD := Start.AtD p L g
  atD_pc h := h.1
  atD_fault h := h.2.1
  guardOk _ gd := gd = none
  guardOk_sound _ h := by subst h; rfl
  inv _ := True
  next := fun s _ => match s with
    | .set => some (some .alloc)
    | .alloc => some (some (if laneOf L g = 0 then .wr else .enter))
    | .wr => some (some .enter)
    | .enter => none

/-- **The MMA warp's complete site machine** from its `setmaxnreg` (pc 1907) to its `ret`
(pc 9205), gluing `S` to `code` via `PTX.V5.SiteMachine.branch`. -/
abbrev M (p : Params) (L : Launch) (g : Nat) : SiteMachine .deferred kernel Assumptions.all L g :=
  SiteMachine.branch (S p L g) (fun _ : Unit => code p L g) Start.exit

/-! ### Event-shape table (`Ev`), ledger (`Cnt`/`cls`), places, and polls -/

@[expose] def wtOp (L : Launch) (v : V) : Fin 10 → BitVec 64 × BitVec 64
  | 0 => (sbW L, i32 0)
  | 1 => (addi (sbW L) 32, i32 0)
  | 2 => (addi (sbW L) 8, i32 0)
  | 3 => (addi (slotAddr L v.slot) 32, v.kvp)
  | 4 => (addi (sbW L) 96, v.pp)
  | 5 => (addi (slotAddr L (slot1 v)) 32, kvp1 v)
  | 6 => (addi (sbW L) 104, v.pp)
  | 7 => (addi (slotAddr L v.slot) 32, v.kvp)
  | 8 => (addi (sbW L) 96, v.pp)
  | 9 => (addi (sbW L) 104, v.pp)

@[expose] def mwOp (L : Launch) (b : Fin 4) : BitVec 64 :=
  if b.val % 2 = 0 then addi (sbW L) 112 else addi (sbW L) 120

@[expose] def cmOp (L : Launch) (v : V) : Fin 12 → BitVec 64 × Int
  | 0 => (addi (sbW L) 80, 0)
  | 1 => (sbW L, 88)
  | 2 => (sbW L, 56)
  | 3 => (addi (sbW L) 80, 0)
  | 4 => (slotAddr L v.slot, 56)
  | 5 => (addi (sbW L) 88, 0)
  | 6 => (slotAddr L (slot1 v), 56)
  | 7 => (sbW L, 16)
  | 8 => (sbW L, 24)
  | 9 => (slotAddr L v.slot, 56)
  | 10 => (BitVec.ofNat 64 (L.sharedBase + 144), 0)
  | 11 => (sbW L, 152)

@[expose] def shSrc (L : Launch) (v : V) : Fin 14 → BitVec 64
  | 0 => ori (andi (shru (BitVec.ofNat 64 (L.sharedBase + 68608)) 4) 16320) 65536
  | 1 => i32 0
  | 2 => i32 128
  | 3 => i32 64
  | 4 => slotDesc L v.slot 67108864
  | 5 => i32 256
  | 6 => slotDesc L (slot1 v) 65536
  | 7 => i32 192
  | 8 => i32 384
  | 9 => i32 64
  | 10 => slotDesc L v.slot 67108864
  | 11 => i32 256
  | 12 => i32 192
  | 13 => i32 384

@[expose] def reqAddr (p : Params) (v : V) : Site → BitVec 64
  | .q0 => truncBits 64 (vbits (addrS p.cuQBase (chosen v.sc))) + BitVec.ofInt 64 0
  | .q1 => truncBits 64 (vbits (addrS p.cuQBase (chosen v.sc))) + BitVec.ofInt 64 4
  | _ => truncBits 64 (vbits (addrS p.usedKBase (chosen v.sc))) + BitVec.ofInt 64 0

@[expose] def wordAddr (p : Params) (L : Launch) (g : Nat) (c : SchedD) : Scan → BitVec 64
  | .first | .second => truncBits 64 (vbits (addrU p.cuQBase (laneW L g))) + BitVec.ofInt 64 0
  | .loop | .loop2 =>
    truncBits 64 (vbits (addrS p.cuQBase (reqOf L g c.grp))) + BitVec.ofInt 64 0

/-- Event-shape table of the main MMA site machine. -/
@[expose] def Ev (p : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  match d.site with
  | .bar1 | .bar2 _ => e.kind = .bar 2 (some 416) .sync
  | .ldAlloc => (∃ a bs, e.kind = .rd a bs) ∨ ∃ f, e.kind = .ub f
  | .bcast => ∃ recv ok,
      e.kind = .shfl .idx (.bits 32 (ori (andi (shru (addi (sbW L) 35840) 4) 16320) 65536)) 0 31
        recv ok
  | .word k =>
      (∃ bs, e.kind = .rd (wordAcc (wordAddr p L g d.v.sc k).toNat) bs) ∨ ∃ f, e.kind = .ub f
  | .down _ => ∃ recv ok, e.kind = .shfl .down (.bits 32 d.v.sc.w) 1 31 recv ok
  | .up _ j => ∃ recv ok,
      e.kind = .shfl .up (.bits 32 (partialAt L g d.v.sc j.val)) (2 ^ j.val) 0 recv ok
  | .total _ => ∃ recv ok, e.kind = .shfl .idx (.bits 32 (prefixD L g d.v.sc)) 31 31 recv ok
  | .vote _ => ∃ b, e.kind = .vote (2 ^ 32 - 1) (votePred p L g d.v.sc) b
  | .pre _ => ∃ recv ok,
      e.kind = .shfl .idx (.bits 32 (prefixD L g d.v.sc))
        (truncBits 32 (addi (popc d.v.sc.bal) (-1))).toNat 31 recv ok
  | .tiles _ => ∃ recv ok,
      e.kind = .shfl .idx (.bits 32 d.v.sc.tl) (truncBits 32 (popc d.v.sc.bal)).toNat 31 recv ok
  | .q0 | .q1 | .uk =>
      (∃ bs, e.kind = .rd (wordAcc (reqAddr p d.v d.site).toNat) bs) ∨ ∃ f, e.kind = .ub f
  | .wt k =>
      (∃ ok, e.kind = .wait (smLoc L g (wtOp L d.v k).1 0)
        ((truncBits 32 (wtOp L d.v k).2).toNat % 2) ok true .cta) ∨ ∃ f, e.kind = .ub f
  | .mw b _ =>
      (∃ ok, e.kind = .wait (smLoc L g (mwOp L b) 0) ((truncBits 32 d.v.pp).toNat % 2) ok true
        .cta) ∨ ∃ f, e.kind = .ub f
  | .sh k => ∃ recv ok, e.kind = .shfl .idx (.bits 32 (shSrc L d.v k)) 0 31 recv ok
  | .eq _ | .ep _ | .ce _ =>
      (∃ inst ld, e.pc = d.site.pc ∧ e.kind = .elect (2 ^ 32 - 1) inst ld) ∨
        ∃ f, e.kind = .ub f
  | .qk _ _ | .pv _ _ => (∃ a s acc ms, e.kind = .tc (.mma a s acc ms)) ∨ ∃ f, e.kind = .ub f
  | .cm c =>
      (∃ s, e.kind = .tc (.commit s) ∧ s.mbar = smLoc L g (cmOp L d.v c).1 (cmOp L d.v c).2 ∧
        s.group = .one) ∨ ∃ f, e.kind = .ub f
  | .relinq _ | .dealloc _ =>
      (∃ dst act, e.kind = .tc (.resource .one dst act)) ∨ ∃ f, e.kind = .ub f
  | .exit _ => e.kind = .exit

/-- The event classes of the MMA ledger. -/
inductive Cnt where
  | acquire (l : Loc)
  | commit (l : Loc)
  | mma
  | bar
  | won
  | lost
  deriving DecidableEq

/-- The classes of an event of lane `g`. -/
@[expose] def cls (L : Launch) (g : Nat) : Cnt → Event → Bool
  | .acquire l, e => match e.kind with | .wait m _ true _ _ => decide (m = l) | _ => false
  | .commit l, e => match e.kind with | .tc (.commit s) => decide (s.mbar = l) | _ => false
  | .mma, e => match e.kind with | .tc (.mma ..) => true | _ => false
  | .bar, e => match e.kind with | .bar .. => true | _ => false
  | .won, e => match e.kind with
    | .elect m _ ld => decide (m = 2 ^ 32 - 1 ∧ ld = laneOf L g) | _ => false
  | .lost, e => match e.kind with
    | .elect m _ ld => decide (m = 2 ^ 32 - 1 ∧ ld ≠ laneOf L g) | _ => false

/-- The MMA warp's machine with its ghost ledger. -/
abbrev MC (p : Params) (L : Launch) (g : Nat) : SiteMachine .deferred kernel Assumptions.all L g :=
  (code p L g).counted (cls L g)

/-! ### Places, closed-form counts, and polls -/

abbrev bl (L : Launch) (g o : Nat) : Loc := ⟨.shared, g / L.block, L.sharedBase + o⟩

@[expose] def ringCount (n s : Nat) : Nat := (n + 2 - s) / 3

@[expose] def Site.ord : Site → Nat
  | .wt k => [1, 2, 9, 20, 21, 29, 35, 64, 65, 73].getD k.val 0
  | .sh k => [3, 4, 10, 22, 23, 24, 30, 36, 37, 66, 67, 68, 74, 75].getD k.val 0
  | .eq b => [5, 11, 31, 44].getD b.val 0
  | .qk b _ => [6, 12, 32, 45].getD b.val 0
  | .ce c => [7, 13, 15, 33, 42, 46, 48, 60, 62, 80, 82, 84].getD c.val 0
  | .cm c => [8, 14, 16, 34, 43, 47, 49, 61, 63, 81, 83, 85].getD c.val 0
  | .ep b => [25, 38, 69, 76].getD b.val 0
  | .pv b j => [26, 39, 70, 77].getD b.val 0 + if 5 < j.val then 2 else 0
  | .mw b _ => [27, 40, 71, 78].getD b.val 0
  | .word k | .down k | .up k _ | .total k => if scanLate k then 100 else 0
  | .vote l | .pre l | .tiles l | .relinq l | .bar2 l | .dealloc l | .exit l => if l then 100 else 0
  | _ => 0

@[expose] def pq (x q r : Nat) : Nat :=
  if 20 ≤ x ∧ x < 60 then r + (if 20 ≤ q ∧ q < 60 ∧ x < q then 1 else 0)
  else if x < q then 1 else 0

@[expose] def ringAcq (q r : Nat) : Nat := pq 2 q r + pq 20 q r + pq 29 q r + pq 64 q r
@[expose] def ringRel (q r : Nat) : Nat := pq 16 q r + pq 43 q r + pq 49 q r + pq 81 q r

@[expose] def acqAt (q r o : Nat) : Nat :=
  (if o = 0 then pq 1 q r else 0) + (if o = 8 then pq 9 q r else 0) +
    (if o = 96 then pq 21 q r + pq 65 q r else 0) + (if o = 104 then pq 35 q r + pq 73 q r else 0) +
    (if o = 112 then pq 27 q r + pq 71 q r else 0) +
    (if o = 120 then pq 40 q r + pq 78 q r else 0) +
    (if 32 ≤ o ∧ o < 56 ∧ o % 8 = 0 then ringCount (ringAcq q r) ((o - 32) / 8) else 0)

@[expose] def commitAt (q r o : Nat) : Nat :=
  (if o = 80 then pq 8 q r + pq 34 q r else 0) + (if o = 88 then pq 14 q r + pq 47 q r else 0) +
    (if o = 16 then pq 61 q r else 0) + (if o = 24 then pq 63 q r else 0) +
    (if o = 144 then pq 83 q r else 0) + (if o = 152 then pq 85 q r else 0) +
    (if 56 ≤ o ∧ o < 80 ∧ o % 8 = 0 then ringCount (ringRel q r) ((o - 56) / 8) else 0)

@[expose] def electAll (q r : Nat) : Nat :=
  pq 5 q r + pq 11 q r + pq 31 q r + pq 44 q r + pq 7 q r + pq 13 q r + pq 15 q r + pq 33 q r +
    pq 42 q r + pq 46 q r + pq 48 q r + pq 60 q r + pq 62 q r + pq 80 q r + pq 82 q r +
    pq 84 q r + pq 25 q r + pq 38 q r + pq 69 q r + pq 76 q r

@[expose] def shAt (q r : Nat) : Nat :=
  pq 3 q r + pq 4 q r + pq 10 q r + pq 22 q r + pq 23 q r + pq 24 q r + pq 30 q r + pq 36 q r +
    pq 37 q r + pq 66 q r + pq 67 q r + pq 68 q r + pq 74 q r + pq 75 q r

abbrev iw (n : Nat) : BitVec 64 := i32 (n : Int)

@[expose] def LoopRegs (v : V) (r : Nat) : Prop :=
  v.slot = iw ((2 * r + 1) % 3) ∧ v.kvp = iw ((2 * r + 1) / 3 % 2) ∧ v.pp = iw (r % 2) ∧
    v.accum = iw (if r = 0 then 0 else 1)

abbrev Bs (p : Params) (L : Launch) (g : Nat) (v : V) : Int := toSigned 32 (r32 (blocks p L g v))

@[expose] def cmQ : List Nat := [8, 14, 16, 34, 43, 47, 49, 61, 63, 81, 83, 85]

@[expose] def cmO (r : Nat) (c : Fin 12) : Nat :=
  [80, 88, 56, 80, 56 + 8 * ((2 * r + 1) % 3), 88, 56 + 8 * ((2 * r + 2) % 3), 16, 24,
    56 + 8 * ((2 * r + 1) % 3), 144, 152].getD c.val 0

@[expose] def Site.pipe : Site → Bool
  | .wt _ | .sh _ | .eq _ | .qk _ _ | .ep _ | .pv _ _ | .mw _ _ | .ce _ | .cm _ => true
  | _ => false

@[expose] def Site.late : Site → Bool
  | .word k | .down k | .up k _ | .total k => scanLate k
  | .vote l | .pre l | .tiles l | .relinq l | .bar2 l | .dealloc l | .exit l => l
  | _ => false

@[expose] def Site.early : Site → Bool
  | .bar1 | .ldAlloc | .bcast => true
  | _ => false

@[expose] def isPoll : Site → Bool
  | .wt _ | .mw _ _ => true
  | _ => false

@[expose] def pollO (r : Nat) : Site → Nat
  | .wt k => [0, 32, 8, 32 + 8 * ((2 * r + 1) % 3), 96, 32 + 8 * ((2 * r + 2) % 3), 104,
      32 + 8 * ((2 * r + 1) % 3), 96, 104].getD k.val 0
  | .mw b _ => if b.val % 2 = 0 then 112 else 120
  | _ => 0

@[expose] def fromLoader (o : Nat) : Bool := o < 96

@[expose] def pollLoc (L : Launch) (g : Nat) (d : D) : Loc :=
  match d.site with
  | .wt k => smLoc L g (wtOp L d.v k).1 0
  | .mw b _ => smLoc L g (mwOp L b) 0
  | _ => bl L g 0

@[expose] def pollPar (L : Launch) (d : D) : Nat :=
  match d.site with
  | .wt k => (truncBits 32 (wtOp L d.v k).2).toNat % 2
  | .mw _ _ => (truncBits 32 d.v.pp).toNat % 2
  | _ => 0

end
end PTX.Kernels.TmlFa4Fwd.Proof.Mma

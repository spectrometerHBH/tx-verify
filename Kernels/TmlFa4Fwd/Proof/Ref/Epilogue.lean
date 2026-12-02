-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Assumptions
public import Kernels.TmlFa4Fwd.Proof.Contracts
public import Kernels.TmlFa4Fwd.Proof.Lib.Arith32
public import Lemmas.V5.Core.Values
public import Lemmas.V5.Machine

public section

/-! # Pure-PCC v5.3 epilogue site machine (`Ref/Epilogue.lean`)

Warp 13 runs from its `setmaxnreg` (pc 2769) to its `ret` (pc 9205). Uses
`PTX.V5.SiteMachine .deferred` with semantic register anchors extracted from `Decoded.kernel`
(zero `Ref.Live`, zero `factsFrom`, zero raw numeric register tuples, zero `Lemmas.Flow`
imports). Preserves the exact `D`, `succ`, `Ev`, `Coords`, `readyLoc`, `freeLoc`, and `ret`
interfaces of the output warp. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Epilogue
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32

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
    | .addr (.cvta _ _ _ d _) => d
    | _ => 0
  | none => 0

/-! ### 32-bit scheduler arithmetic -/

/-- The CTA index, the tile the CTA owns. -/
abbrev ctaW (L : Launch) (g : Nat) : BitVec 64 := BitVec.ofNat 64 (g / L.block)

/-- A 32-bit word value. -/
abbrev w32 (x : BitVec 64) : Value := .bits 32 x

/-- The lane index as `%laneid` reads it. -/
abbrev laneW (L : Launch) (g : Nat) : BitVec 64 := truncBits 32 (BitVec.ofNat 64 (laneOf L g))

/-- A 32-bit parameter word as `ld.param` reads it. -/
abbrev paramW (n : Nat) : BitVec 64 := truncBits 32 (BitVec.ofNat 64 n)

/-- The heads as `ld.param` reads them. -/
abbrev headsW (p : Params) : BitVec 64 := paramW p.heads

/-- The tiles of 256 rows that a request of `dn - w` rows needs (rounded up). -/
@[expose] def tilesOf (dn w : BitVec 64) : BitVec 64 :=
  let r := sub32 dn w
  let s := add32 r (shru (shrs r 31) 24)
  add32 (shrs s 8) (sel (scmpi .gt .s r (-1) && scmp .ne .b r (andi s (-256))) (i32 1) (i32 0))

/-- The partial sums of the five `up` steps: lane `l` adds the count of lane `l - 1`, then the
sums `2`, `4`, `8`, `16` lanes below. -/
abbrev ps1 (lane tl u : BitVec 64) : BitVec 64 := add32 (sel (scmpi .eq .b lane 0) (i32 0) u) tl
abbrev psk (lane s u : BitVec 64) (k : Int) : BitVec 64 :=
  add32 s (sel (scmpi .gt .u lane k) u (i32 0))

/-- The inclusive prefix sum of the tile counts that the five `up` shuffles build. -/
abbrev prefixOf (lane tl u1 u2 u4 u8 u16 : BitVec 64) : BitVec 64 :=
  psk lane (psk lane (psk lane (psk lane (ps1 lane tl u1) u2 1) u4 3) u8 7) u16 15

/-- A global address: a 64-bit base plus four times an unsigned (`wide.u32`) or signed
(`wide.s32`) 32-bit index. -/
abbrev addrU (base : Nat) (i : BitVec 64) : Value :=
  .bits 64 (truncBits 64 (truncBits 64 (BitVec.ofNat 64 base) +
    truncBits 64 (BitVec.ofNat 64 ((r32 i).toNat * (i32 4).toNat))))

abbrev addrS (base : Nat) (i : BitVec 64) : Value :=
  .bits 64 (truncBits 64 (truncBits 64 (BitVec.ofNat 64 base) +
    truncBits 64 (truncBits (2 * 32)
      (BitVec.ofInt 64 (toSigned 32 (r32 i) * toSigned 32 (i32 4))))))

/-! ### Site PCs -/

/-- The second pass. -/
@[expose] def Scan.late : Scan → Bool
  | .second | .loop2 => true
  | _ => false

@[expose] def Scan.word : Scan → Nat
  | .first => 2776 | .loop => 2835 | .second => 2989 | .loop2 => 3043

@[expose] def Scan.down : Scan → Nat
  | .first => 2777 | .loop => 2837 | .second => 2990 | .loop2 => 3045

@[expose] def Scan.up : Scan → Nat
  | .first => 2796 | .loop => 2858 | .second => 3009 | .loop2 => 3066

@[expose] def Scan.total : Scan → Nat
  | .first => 2816 | .loop => 2873 | .second => 3024 | .loop2 => 3081

@[expose] def Site.pc : Site → Nat
  | .start => 2769
  | .word k => k.word
  | .down k => k.down
  | .up .first j => 2796 + 4 * j.val
  | .up k j => k.up + 3 * j.val
  | .total k => k.total
  | .vote l => if l then 3092 else 2887
  | .pre l => if l then 3097 else 2894
  | .tiles l => if l then 3098 else 2898
  | .q0 => 2953
  | .q1 => 2954
  | .ready st => if st = 0 then 2958 else 2972
  | .store 0 b => [2963, 2965, 2967, 2969].getD b.val 0
  | .store _ b => 2976 + b.val
  | .commit st => if st = 0 then 2970 else 2980
  | .drain st => if st = 0 then 2981 else 2984
  | .free st => if st = 0 then 2983 else 2985
  | .exit _ => 9205

/-! ### Abstract state & coordinates -/

/-- A state: the site, the words the warp's events returned in the current round, and the
scheduler's loop state. -/
structure D where
  site : Site
  /-- The lane's cumulative offset of the round. -/
  w : BitVec 64 := 0
  /-- The next lane's offset (`down`). -/
  dn : BitVec 64 := 0
  /-- The lane's tile count of the round. -/
  tl : BitVec 64 := 0
  /-- The five `up` shuffles. -/
  u1 : BitVec 64 := 0
  u2 : BitVec 64 := 0
  u4 : BitVec 64 := 0
  u8 : BitVec 64 := 0
  u16 : BitVec 64 := 0
  /-- Lane 31's prefix sum: the round's tile count. -/
  tot : BitVec 64 := 0
  /-- The first request of the round's group, before the round's step of 31. -/
  grp : BitVec 64 := 0
  /-- The tiles before the round's group. -/
  acc : BitVec 64 := 0
  /-- The last group's first request, and the tiles through it, when the scan stops. -/
  gx : BitVec 64 := 0
  cur : BitVec 64 := 0
  /-- The ballot, the chosen request's prefix (times the heads) and tile count. -/
  bal : BitVec 64 := 0
  pv : BitVec 64 := 0
  nt : BitVec 64 := 0
  /-- The chosen request's two offsets. -/
  c0 : BitVec 64 := 0
  c1 : BitVec 64 := 0

/-- The batch size as the scan of pass `late` reads it. -/
@[expose] def batchOf (p : Params) (late : Bool) : BitVec 64 :=
  if late then paramW p.batch else BitVec.ofNat 64 p.batch

/-- The condition of skipping a lane's tile count: past the batch, or lane 31. -/
@[expose] def skipFirst (p : Params) (L : Launch) (g : Nat) : Bool :=
  !(scmpi .ne .b (laneW L g) 31 && scmp .lt .s (laneW L g) (BitVec.ofNat 64 p.batch))

/-- The request a loop round's lane reads: the group's first request plus 31 plus the lane. -/
abbrev reqOf (L : Launch) (g : Nat) (grp : BitVec 64) : BitVec 64 :=
  add32 (addi grp 31) (laneW L g)

/-- The condition of skipping a loop round's tile count. -/
@[expose] def skipLoop (p : Params) (L : Launch) (g : Nat) (late : Bool) (grp : BitVec 64) : Bool :=
  scmpi .eq .b (laneW L g) 31 || scmp .ge .s (reqOf L g grp) (batchOf p late)

/-- The tile count computed from the next lane's offset `x` in scan `k`. -/
@[expose]
def tlOf (p : Params) (L : Launch) (g : Nat) (k : Scan) (d : D) (x : BitVec 64) : BitVec 64 :=
  match k with
  | .first | .second => sel (skipFirst p L g) (i32 0) (tilesOf x d.w)
  | .loop => sel (skipLoop p L g false d.grp) (i32 0) (tilesOf x d.w)
  | .loop2 => sel (skipLoop p L g true d.grp) (i32 0) (tilesOf x d.w)

/-- The lane's prefix sum of the round. -/
abbrev prefixD (L : Launch) (g : Nat) (d : D) : BitVec 64 :=
  prefixOf (laneW L g) d.tl d.u1 d.u2 d.u4 d.u8 d.u16

/-- The partial sums of a state's scan: `0` the tile count, `5` the inclusive prefix. -/
@[expose] def partialAt (L : Launch) (g : Nat) (d : D) (j : Nat) : BitVec 64 :=
  let lane := laneW L g
  let s1 := ps1 lane d.tl d.u1
  let s2 := psk lane s1 d.u2 1
  let s3 := psk lane s2 d.u4 3
  let s4 := psk lane s3 d.u8 7
  match j with
  | 0 => d.tl
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | 4 => s4
  | _ => psk lane s4 d.u16 15

/-- The chosen request's coordinates: the request's row base `2^30 - rows + 256 tile` and its
head, from the chosen request's tile count `nt` and the tiles before it; and the operands of
the code's two divisions. -/
structure Coords where
  row : BitVec 64
  head : BitVec 64
  n1 : BitVec 64
  d1 : BitVec 64
  n2 : BitVec 64
  d2 : BitVec 64

@[expose] def coords (p : Params) (L : Launch) (g : Nat) (d : D) : Coords :=
  let heads := headsW p
  let k := paramW 800
  let r1207 := sub32 d.cur (mul32 d.tot heads)
  let r2357 := sub32 (ctaW L g) (add32 r1207 d.pv)
  let r2358 := shl d.nt 8
  let r2366 := sel (scmp .gt .s (shrs r2358 3) k) (sel (scmp .gt .s (shrs r2358 4) k)
    (sel (scmp .gt .s (shrs r2358 5) k) (sel (scmp .gt .s (shrs r2358 6) k) (i32 1) (i32 2))
      (i32 4)) (i32 8)) (i32 16)
  let r2367 := min32 r2366 heads
  let r2368 := mul32 r2367 d.nt
  let r2373 := fdiv r2357 r2368
  let r2375 := sub32 r2357 (mul32 r2373 r2368)
  let r2376 := mul32 r2373 r2367
  let r2379 := sel (scmp .gt .s (add32 r2376 r2367) heads) (sub32 heads r2376) r2367
  let r2384 := fdiv r2375 r2379
  ⟨addi (shl (add32 d.nt (not32 r2384)) 8) 1073741824,
   sub32 (add32 r2375 r2376) (mul32 r2384 r2379), r2357, r2368, r2375, r2379⟩

/-- The chosen request: the ballot's count past the group's first request. -/
abbrev chosen (d : D) : BitVec 64 := add32 (popc d.bal) d.gx

/-- The loop scan of pass `late`. -/
@[expose] def loopOf (late : Bool) : Scan := if late then .loop2 else .loop

/-- The end of the scan of pass `late`. -/
@[expose] def scanExit (p : Params) (late : Bool) (d : D) (gx cur : BitVec 64) : D :=
  if scmp .ge .s gx (batchOf p late) then { d with site := .exit late }
  else { d with site := .vote late, gx := gx, cur := cur }

/-- The loop head of pass `late` with group start `grp` and tiles `acc` before it. -/
@[expose]
def loopHead (p : Params) (L : Launch) (g : Nat) (late : Bool) (d : D) (grp acc : BitVec 64) :
    D :=
  if scmp .ge .s (addi grp 31) (batchOf p late) then
    scanExit p late d (min32 (addi grp 31) (batchOf p late)) (addi (ctaW L g) 1)
  else if scmp .gt .s (reqOf L g grp) (batchOf p late) then
    { d with site := .down (loopOf late), grp := grp, acc := acc, w := i32 0 }
  else { d with site := .word (loopOf late), grp := grp, acc := acc }

/-- After lane 31's prefix sum `x` of a round of scan `k`. -/
@[expose]
def afterTotal (p : Params) (L : Launch) (g : Nat) (k : Scan) (d : D) (x : BitVec 64) : D :=
  let d := { d with tot := x }
  match k with
  | .first | .second =>
    if scmp .gt .s (mul32 x (headsW p)) (ctaW L g) then
      scanExit p k.late d (i32 0) (mul32 x (headsW p))
    else loopHead p L g k.late d (i32 0) (mul32 x (headsW p))
  | .loop | .loop2 =>
    if scmp .le .s (mad32 x (headsW p) d.acc) (ctaW L g) then
      loopHead p L g k.late d (min32 (addi d.grp 31) (batchOf p k.late))
        (mad32 x (headsW p) d.acc)
    else scanExit p k.late d (min32 (addi d.grp 31) (batchOf p k.late))
      (mad32 x (headsW p) d.acc)

/-! ### Transitions -/

/-- Follow a 32-bit word. -/
@[expose] def word32 (v : Value) (f : BitVec 64 → D) : Option (Option D) :=
  match v with
  | .bits 32 x => some (some (f x))
  | _ => some none

/-- After the chosen request's tile count `x`: the coordinates, then the writeback if the
request exists. A division without a rule faults the thread. -/
@[expose] def afterTiles (p : Params) (L : Launch) (g : Nat) (d : D) (x : BitVec 64) : Option D :=
  let d := { d with nt := x }
  if divOk (coords p L g d).n1 (coords p L g d).d1 then
    if divOk (coords p L g d).n2 (coords p L g d).d2 then
      some (if scmp .lt .s (chosen d) (paramW p.batch) then { d with site := .q0 }
        else { d with site := .exit false })
    else none
  else none

/-- The next store of stage `st`, or its commit. -/
@[expose] def storeNext (st : Fin 2) : Fin 4 → Site
  | 0 => .store st 1
  | 1 => .store st 2
  | 2 => .store st 3
  | 3 => .commit st

/-- The successor after event `e`. -/
@[expose] def succ (p : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match d.site with
  | .start =>
    some (some (if scmp .gt .s (laneW L g) (BitVec.ofNat 64 p.batch) then
      { d with site := .down .first, w := i32 0 } else { d with site := .word .first }))
  | .word k =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => word32 v fun x => { d with site := .down k, w := x }
      | .error _ => none
    | _ => none
  | .down k =>
    match e.kind with
    | .shfl _ _ _ _ v _ => word32 v fun x =>
      { d with site := .up k 0, dn := x, tl := tlOf p L g k d x }
    | _ => none
  | .up k j =>
    match e.kind with
    | .shfl _ _ _ _ v _ => word32 v fun x =>
      match j with
      | 0 => { d with site := .up k 1, u1 := x }
      | 1 => { d with site := .up k 2, u2 := x }
      | 2 => { d with site := .up k 3, u4 := x }
      | 3 => { d with site := .up k 4, u8 := x }
      | 4 => { d with site := .total k, u16 := x }
    | _ => none
  | .total k =>
    match e.kind with
    | .shfl _ _ _ _ v _ => word32 v (afterTotal p L g k d)
    | _ => none
  | .vote late =>
    match e.kind with
    | .vote _ _ b =>
      let d := { d with bal := BitVec.ofNat 64 b.toNat }
      some (some (if scmpi .eq .b d.bal 0 then { d with site := .tiles late, pv := i32 0 }
        else { d with site := .pre late }))
    | _ => none
  | .pre late =>
    match e.kind with
    | .shfl _ _ _ _ v _ => word32 v fun x =>
      if late then { d with site := .tiles true }
      else { d with site := .tiles false, pv := mul32 x (headsW p) }
    | _ => none
  | .tiles late =>
    match e.kind with
    | .shfl _ _ _ _ v _ =>
      match v with
      | .bits 32 x => if late then some (some { d with site := .exit true })
        else (afterTiles p L g d x).map some
      | _ => some none
    | _ => none
  | .q0 =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => word32 v fun x => { d with site := .q1, c0 := x }
      | .error _ => none
    | _ => none
  | .q1 =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => word32 v fun x => { d with site := .ready 0, c1 := x }
      | .error _ => none
    | _ => none
  | .ready st =>
    match e.kind with
    | .wait _ _ ok _ _ => some (some (if ok then { d with site := .store st 0 } else d))
    | _ => none
  | .store st b => some (some { d with site := storeNext st b })
  | .commit 0 => some (some { d with site := .ready 1 })
  | .commit 1 => some (some { d with site := .drain 0 })
  | .drain st => some (some { d with site := .free st })
  | .free 0 => some (some { d with site := .drain 1 })
  | .free 1 =>
    some (some (if scmp .gt .s (laneW L g) (paramW p.batch) then
      { d with site := .down .second, w := i32 0 } else { d with site := .word .second }))
  | .exit _ => none

/-! ### Semantic register predicates (`AtD`) -/

/-- The 9 startup registers invariant throughout the epilogue warp's lifetime. -/
@[expose] def BaseRegs (p : Params) (L : Launch) (g : Nat) (t : TState) : Prop :=
  t.regs (dstRegAt 35) = some (b32 13) ∧
  t.regs (dstRegAt 174) = some (w32 (ctaW L g)) ∧
  t.regs (dstRegAt 1901) = some (b32 (L.sharedBase + 68608)) ∧
  t.regs (dstRegAt 131) = some (b32 (L.sharedBase + 208)) ∧
  t.regs (dstRegAt 25) = some (b32 L.sharedBase) ∧
  t.regs (dstRegAt 149) = some (b32 (L.sharedBase + 224)) ∧
  t.regs (dstRegAt 17) = some (.ptr 64 false (.param (param 10)) 0) ∧
  t.regs (dstRegAt 12) = some (b64 p.cuQBase) ∧
  t.regs (dstRegAt 19) = some (b64 p.cuQBase)

/-- Registers established after `.down .first` and invariant through the rest of the epilogue. -/
@[expose] def PostFirstRegs (p : Params) (L : Launch) (g : Nat) (t : TState) : Prop :=
  t.regs (dstRegAt 2770) = some (w32 (laneW L g)) ∧
  t.regs (dstRegAt 2783) = some (.pred (skipFirst p L g)) ∧
  t.regs (dstRegAt 2795) = some (w32 (headsW p))

/-- The five lane predicates of an `up` scan round, anchored at their defining PCs. -/
@[expose] def LanePredsAt (L : Launch) (g pc0 pc1 pc2 pc3 pc4 : Nat) (t : TState) : Prop :=
  t.regs (dstRegAt pc0) = some (.pred (scmpi .gt .u (laneW L g) 15)) ∧
  t.regs (dstRegAt pc1) = some (.pred (scmpi .gt .u (laneW L g) 7)) ∧
  t.regs (dstRegAt pc2) = some (.pred (scmpi .gt .u (laneW L g) 3)) ∧
  t.regs (dstRegAt pc3) = some (.pred (scmpi .gt .u (laneW L g) 1)) ∧
  t.regs (dstRegAt pc4) = some (.pred (scmpi .eq .b (laneW L g) 0))

/-- The partial-sum register needed at `.up _ j`, anchored at its defining PC. -/
@[expose] def PartialUpAt (L : Launch) (g : Nat) (d : D) (j : Fin 5)
    (p1 p2 p3 p4 : Nat) (t : TState) : Prop :=
  match j with
  | 0 => True
  | 1 => t.regs (dstRegAt p1) = some (w32 (partialAt L g d 1))
  | 2 => t.regs (dstRegAt p2) = some (w32 (partialAt L g d 2))
  | 3 => t.regs (dstRegAt p3) = some (w32 (partialAt L g d 3))
  | 4 => t.regs (dstRegAt p4) = some (w32 (partialAt L g d 4))

/-- The four loop-carried registers of a loop scan round (`late`), anchored at defining PCs. -/
@[expose] def LoopRegsAt (p : Params) (L : Launch) (g : Nat) (late : Bool) (d : D)
    (pCta1 pReq pAcc pGrp : Nat) (t : TState) : Prop :=
  t.regs (dstRegAt pCta1) = some (w32 (addi (ctaW L g) 1)) ∧
  t.regs (dstRegAt pReq) = some (w32 (reqOf L g d.grp)) ∧
  t.regs (dstRegAt pAcc) = some (w32 d.acc) ∧
  t.regs (dstRegAt pGrp) = some (w32 (min32 (addi d.grp 31) (batchOf p late)))

/-- A ballot's predicate at a state: the lane's prefix of work is at most the CTA's tile. -/
@[expose] def votePred (p : Params) (L : Launch) (g : Nat) (d : D) : Bool :=
  scmp .le .s (mad32 (prefixD L g d) (headsW p) (sub32 d.cur (mul32 d.tot (headsW p))))
    (ctaW L g)

/-- Registers common to the writeback phase (`.q0` through `.free 1`). -/
@[expose] def WriteBaseRegs (p : Params) (L : Launch) (g : Nat) (t : TState) : Prop :=
  BaseRegs p L g t ∧
  PostFirstRegs p L g t ∧
  t.regs (dstRegAt 2950) = some (.pred (scmp .gt .s (laneW L g) (paramW p.batch))) ∧
  t.regs (dstRegAt 2949) = some (w32 (paramW p.batch))

/-- Registers live during the tensor-store stages (`.store 0 _` through `.store 1 3`). -/
@[expose] def StoreRegs (p : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  let c := coords p L g d
  let row := sub32 (add32 c.row d.c0) d.c1
  t.regs (dstRegAt 2941) = some (w32 c.head) ∧
  t.regs (dstRegAt 2954) = some (w32 d.c1) ∧
  t.regs (dstRegAt 2956) = some (w32 row) ∧
  t.regs (dstRegAt 2957) = some (w32 (i32 0)) ∧
  t.regs (dstRegAt 2961) = some (.ptr 64 true (.param (param 10)) 0) ∧
  t.regs (dstRegAt 2962) = some (b64 0)

/-- Registers live at each epilogue site (semantic anchors only, zero raw register tuples). -/
@[expose] def SiteRegs (p : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  match d.site with
  | .start =>
    BaseRegs p L g t ∧ t.regs (dstRegAt 2768) = some (b32 p.batch)
  | .word .first =>
    BaseRegs p L g t ∧ t.regs (dstRegAt 2768) = some (b32 p.batch) ∧
    t.regs (dstRegAt 2770) = some (w32 (laneW L g)) ∧
    t.regs (dstRegAt 2775) = some (addrU p.cuQBase (laneW L g))
  | .down .first =>
    BaseRegs p L g t ∧ t.regs (dstRegAt 2768) = some (b32 p.batch) ∧
    t.regs (dstRegAt 2770) = some (w32 (laneW L g)) ∧
    t.regs (dstRegAt 2772) = some (w32 d.w)
  | .up .first j =>
    BaseRegs p L g t ∧ PostFirstRegs p L g t ∧
    t.regs (dstRegAt 2768) = some (b32 p.batch) ∧
    t.regs (dstRegAt 2782) = some (w32 d.tl) ∧
    PartialUpAt L g d j 2799 2803 2807 2811 t
  | .total .first =>
    BaseRegs p L g t ∧ PostFirstRegs p L g t ∧
    t.regs (dstRegAt 2768) = some (b32 p.batch) ∧
    t.regs (dstRegAt 2782) = some (w32 d.tl) ∧
    t.regs (dstRegAt 2815) = some (w32 (prefixD L g d))
  | .word .loop =>
    BaseRegs p L g t ∧ PostFirstRegs p L g t ∧
    t.regs (dstRegAt 2768) = some (b32 p.batch) ∧
    LoopRegsAt p L g false d 2821 2829 2823 2826 t ∧
    t.regs (dstRegAt 2834) = some (addrS p.cuQBase (reqOf L g d.grp))
  | .down .loop =>
    BaseRegs p L g t ∧ PostFirstRegs p L g t ∧
    t.regs (dstRegAt 2768) = some (b32 p.batch) ∧
    LoopRegsAt p L g false d 2821 2829 2823 2826 t ∧
    t.regs (dstRegAt 2836) = some (.pred (scmpi .eq .b (laneW L g) 31)) ∧
    t.regs (dstRegAt 2831) = some (w32 d.w)
  | .up .loop j =>
    BaseRegs p L g t ∧ PostFirstRegs p L g t ∧
    t.regs (dstRegAt 2768) = some (b32 p.batch) ∧
    LoopRegsAt p L g false d 2821 2829 2823 2826 t ∧
    LanePredsAt L g 2853 2854 2855 2856 2857 t ∧
    t.regs (dstRegAt 2782) = some (w32 d.tl) ∧
    PartialUpAt L g d j 2860 2863 2866 2869 t
  | .total .loop =>
    BaseRegs p L g t ∧ PostFirstRegs p L g t ∧
    t.regs (dstRegAt 2768) = some (b32 p.batch) ∧
    LoopRegsAt p L g false d 2821 2829 2823 2826 t ∧
    t.regs (dstRegAt 2782) = some (w32 d.tl) ∧
    t.regs (dstRegAt 2815) = some (w32 (prefixD L g d))
  | .vote false =>
    BaseRegs p L g t ∧ PostFirstRegs p L g t ∧
    t.regs (dstRegAt 2886) = some (.pred (votePred p L g d)) ∧
    t.regs (dstRegAt 2884) = some (w32 (sub32 d.cur (mul32 d.tot (headsW p)))) ∧
    t.regs (dstRegAt 2819) = some (w32 d.gx) ∧
    t.regs (dstRegAt 2782) = some (w32 d.tl) ∧
    t.regs (dstRegAt 2815) = some (w32 (prefixD L g d))
  | .pre false =>
    BaseRegs p L g t ∧ PostFirstRegs p L g t ∧
    t.regs (dstRegAt 2884) = some (w32 (sub32 d.cur (mul32 d.tot (headsW p)))) ∧
    t.regs (dstRegAt 2782) = some (w32 d.tl) ∧
    t.regs (dstRegAt 2815) = some (w32 (prefixD L g d)) ∧
    t.regs (dstRegAt 2888) = some (w32 (popc d.bal)) ∧
    t.regs (dstRegAt 2893) = some (w32 (addi (popc d.bal) (-1))) ∧
    t.regs (dstRegAt 2889) = some (w32 (chosen d))
  | .tiles false =>
    BaseRegs p L g t ∧ PostFirstRegs p L g t ∧
    t.regs (dstRegAt 2884) = some (w32 (sub32 d.cur (mul32 d.tot (headsW p)))) ∧
    t.regs (dstRegAt 2782) = some (w32 d.tl) ∧
    t.regs (dstRegAt 2888) = some (w32 (popc d.bal)) ∧
    t.regs (dstRegAt 2889) = some (w32 (chosen d)) ∧
    t.regs (dstRegAt 2891) = some (w32 d.pv) ∧
    t.regs (dstRegAt 2897) = some (w32 (paramW p.batch)) ∧
    t.regs (dstRegAt 2896) = some (w32 (paramW 800))
  | .q0 =>
    WriteBaseRegs p L g t ∧
    t.regs (dstRegAt 2946) = some (w32 (coords p L g d).row) ∧
    t.regs (dstRegAt 2941) = some (w32 (coords p L g d).head) ∧
    t.regs (dstRegAt 2952) = some (addrS p.cuQBase (chosen d))
  | .q1 =>
    WriteBaseRegs p L g t ∧
    t.regs (dstRegAt 2946) = some (w32 (coords p L g d).row) ∧
    t.regs (dstRegAt 2941) = some (w32 (coords p L g d).head) ∧
    t.regs (dstRegAt 2952) = some (addrS p.cuQBase (chosen d)) ∧
    t.regs (dstRegAt 2953) = some (w32 d.c0)
  | .ready 0 =>
    WriteBaseRegs p L g t ∧
    t.regs (dstRegAt 2941) = some (w32 (coords p L g d).head) ∧
    t.regs (dstRegAt 2954) = some (w32 d.c1) ∧
    t.regs (dstRegAt 2956) = some (w32 (sub32 (add32 (coords p L g d).row d.c0) d.c1)) ∧
    t.regs (dstRegAt 2957) = some (w32 (i32 0))
  | .store 0 b =>
    WriteBaseRegs p L g t ∧ StoreRegs p L g d t ∧
    (1 ≤ b.val → t.regs (dstRegAt 2964) = some (w32 (i32 32))) ∧
    (2 ≤ b.val → t.regs (dstRegAt 2966) = some (w32 (i32 64))) ∧
    (3 ≤ b.val → t.regs (dstRegAt 2968) = some (w32 (i32 96)))
  | .commit 0 =>
    WriteBaseRegs p L g t ∧ StoreRegs p L g d t ∧
    t.regs (dstRegAt 2964) = some (w32 (i32 32)) ∧
    t.regs (dstRegAt 2966) = some (w32 (i32 64)) ∧
    t.regs (dstRegAt 2968) = some (w32 (i32 96))
  | .ready 1 =>
    WriteBaseRegs p L g t ∧ StoreRegs p L g d t ∧
    t.regs (dstRegAt 2964) = some (w32 (i32 32)) ∧
    t.regs (dstRegAt 2966) = some (w32 (i32 64)) ∧
    t.regs (dstRegAt 2968) = some (w32 (i32 96)) ∧
    t.regs (dstRegAt 2971) = some (w32 (addi (BitVec.ofNat 64 L.sharedBase) 216))
  | .store 1 _ =>
    WriteBaseRegs p L g t ∧ StoreRegs p L g d t ∧
    t.regs (dstRegAt 2964) = some (w32 (i32 32)) ∧
    t.regs (dstRegAt 2966) = some (w32 (i32 64)) ∧
    t.regs (dstRegAt 2968) = some (w32 (i32 96)) ∧
    t.regs (dstRegAt 2975) =
      some (w32 (addi (sub32 (add32 (coords p L g d).row d.c0) d.c1) 128))
  | .commit 1 | .drain 0 =>
    WriteBaseRegs p L g t ∧ t.regs (dstRegAt 2957) = some (w32 (i32 0))
  | .free 0 | .drain 1 | .free 1 =>
    WriteBaseRegs p L g t ∧
    t.regs (dstRegAt 2957) = some (w32 (i32 0)) ∧
    t.regs (dstRegAt 2982) = some (w32 (i32 1))
  | .word .second =>
    BaseRegs p L g t ∧ PostFirstRegs p L g t ∧
    t.regs (dstRegAt 2949) = some (w32 (paramW p.batch)) ∧
    t.regs (dstRegAt 2988) = some (addrU p.cuQBase (laneW L g))
  | .down .second =>
    BaseRegs p L g t ∧ PostFirstRegs p L g t ∧
    t.regs (dstRegAt 2949) = some (w32 (paramW p.batch)) ∧
    t.regs (dstRegAt 2957) = some (w32 d.w)
  | .up .second j =>
    BaseRegs p L g t ∧ PostFirstRegs p L g t ∧
    t.regs (dstRegAt 2949) = some (w32 (paramW p.batch)) ∧
    LanePredsAt L g 3004 3005 3006 3007 3008 t ∧
    t.regs (dstRegAt 2992) = some (w32 d.tl) ∧
    PartialUpAt L g d j 3011 3014 3017 3020 t
  | .total .second =>
    BaseRegs p L g t ∧ PostFirstRegs p L g t ∧
    t.regs (dstRegAt 2949) = some (w32 (paramW p.batch)) ∧
    t.regs (dstRegAt 2992) = some (w32 d.tl) ∧
    t.regs (dstRegAt 3023) = some (w32 (prefixD L g d))
  | .word .loop2 =>
    BaseRegs p L g t ∧ PostFirstRegs p L g t ∧
    t.regs (dstRegAt 2949) = some (w32 (paramW p.batch)) ∧
    LoopRegsAt p L g true d 3029 3037 3031 3034 t ∧
    t.regs (dstRegAt 3042) = some (addrS p.cuQBase (reqOf L g d.grp))
  | .down .loop2 =>
    BaseRegs p L g t ∧ PostFirstRegs p L g t ∧
    t.regs (dstRegAt 2949) = some (w32 (paramW p.batch)) ∧
    LoopRegsAt p L g true d 3029 3037 3031 3034 t ∧
    t.regs (dstRegAt 3044) = some (.pred (scmpi .eq .b (laneW L g) 31)) ∧
    t.regs (dstRegAt 3039) = some (w32 d.w)
  | .up .loop2 j =>
    BaseRegs p L g t ∧ PostFirstRegs p L g t ∧
    t.regs (dstRegAt 2949) = some (w32 (paramW p.batch)) ∧
    LoopRegsAt p L g true d 3029 3037 3031 3034 t ∧
    LanePredsAt L g 3061 3062 3063 3064 3065 t ∧
    t.regs (dstRegAt 2992) = some (w32 d.tl) ∧
    PartialUpAt L g d j 3068 3071 3074 3077 t
  | .total .loop2 =>
    BaseRegs p L g t ∧ PostFirstRegs p L g t ∧
    t.regs (dstRegAt 2949) = some (w32 (paramW p.batch)) ∧
    LoopRegsAt p L g true d 3029 3037 3031 3034 t ∧
    t.regs (dstRegAt 2992) = some (w32 d.tl) ∧
    t.regs (dstRegAt 3023) = some (w32 (prefixD L g d))
  | .vote true =>
    BaseRegs p L g t ∧ PostFirstRegs p L g t ∧
    t.regs (dstRegAt 3091) = some (.pred (votePred p L g d)) ∧
    t.regs (dstRegAt 2992) = some (w32 d.tl) ∧
    t.regs (dstRegAt 3023) = some (w32 (prefixD L g d))
  | .pre true =>
    BaseRegs p L g t ∧ PostFirstRegs p L g t ∧
    t.regs (dstRegAt 2992) = some (w32 d.tl) ∧
    t.regs (dstRegAt 3023) = some (w32 (prefixD L g d)) ∧
    t.regs (dstRegAt 3093) = some (w32 (popc d.bal)) ∧
    t.regs (dstRegAt 3096) = some (w32 (addi (popc d.bal) (-1)))
  | .tiles true =>
    BaseRegs p L g t ∧ PostFirstRegs p L g t ∧
    t.regs (dstRegAt 2992) = some (w32 d.tl) ∧
    t.regs (dstRegAt 3093) = some (w32 (popc d.bal))
  | .exit _ => True

/-- Concrete state predicate of the epilogue site machine. -/
@[expose] def AtD (p : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = d.site.pc ∧ t.fault = none ∧ t.sub = 0 ∧ t.acc = [] ∧ SiteRegs p L g d t

/-- The output warp as a Pure-PCC v5.3 `SiteMachine .deferred`. -/
@[expose, reducible]
def code (p : Params) (L : Launch) (g : Nat) : SiteMachine .deferred kernel Assumptions.all L g
    where
  D := D
  init := ⟨.start, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  pc := (·.site.pc)
  AtD := AtD p L g
  atD_pc h := h.1
  atD_fault h := h.2.1
  guardOk _ g := g = none
  guardOk_sound _ h := by subst h; rfl
  inv _ := True
  next := succ p L g

/-! ### Event shapes (`Ev`) and return kinds (`ret`) -/

/-- Stage `st`'s ready barrier (`sb + 208`, `sb + 216`) and free barrier (`sb + 224`,
`sb + 232`) of the thread's CTA. -/
@[expose] def readyLoc (L : Launch) (g : Nat) (st : Fin 2) : Loc :=
  ⟨.shared, g / L.block, L.sharedBase + (208 + 8 * st.val)⟩

@[expose] def freeLoc (L : Launch) (g : Nat) (st : Fin 2) : Loc :=
  ⟨.shared, g / L.block, L.sharedBase + (224 + 8 * st.val)⟩

/-- A tensor store, or undefined behaviour. -/
@[expose] def isStore (e : Event) : Bool :=
  match e.kind with | .tensorStore .. => true | .ub _ => true | _ => false

/-- A bulk-group commit; an arrival; a bulk-group read wait. -/
@[expose] def isCommit (e : Event) : Bool := match e.kind with | .bulkCommit => true | _ => false
@[expose] def isArrive (e : Event) : Bool := match e.kind with | .arrive .. => true | _ => false
@[expose]
def isWait (e : Event) : Bool := match e.kind with | .bulkWait .read _ => true | _ => false

/-- The bits of a value (`0` for a value of another kind). -/
@[expose] def vbits : Value → BitVec 64
  | .bits _ x => x
  | _ => 0

/-- The address a read site reads: the lane's request, the loop round's, or the chosen request's
two offsets. -/
@[expose] def rdAddr (p : Params) (L : Launch) (g : Nat) (d : D) : BitVec 64 :=
  match d.site with
  | .word .first | .word .second =>
    truncBits 64 (vbits (addrU p.cuQBase (laneW L g))) + BitVec.ofInt 64 0
  | .word _ => truncBits 64 (vbits (addrS p.cuQBase (reqOf L g d.grp))) + BitVec.ofInt 64 0
  | .q0 => truncBits 64 (vbits (addrS p.cuQBase (chosen d))) + BitVec.ofInt 64 0
  | .q1 => truncBits 64 (vbits (addrS p.cuQBase (chosen d))) + BitVec.ofInt 64 4
  | _ => 0

/-- The footprint of a read of the 32-bit word at global address `n`. -/
@[expose] def wordAcc (n : Nat) : Acc := { loc := globalLoc n, size := 4 }

/-- The sites of a shuffle; of a ballot. -/
@[expose] def Site.shfl : Site → Bool
  | .down _ | .up _ _ | .total _ | .pre _ | .tiles _ => true
  | _ => false

@[expose] def Site.ballot : Site → Bool
  | .vote _ => true
  | _ => false

/-- The event-shape table of the output warp. -/
@[expose] def Ev (p : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  match d.site with
  | .start => ∃ inc n inst, e.kind = .setMaxReg inc n inst
  | .word _ | .q0 | .q1 =>
      (∃ bs, e.kind = .rd (wordAcc (rdAddr p L g d).toNat) bs) ∨ ∃ f, e.kind = .ub f
  | .down _ => ∃ recv ok, e.kind = .shfl .down (.bits 32 d.w) 1 31 recv ok
  | .up _ j => ∃ recv ok,
      e.kind = .shfl .up (.bits 32 (partialAt L g d j.val)) (2 ^ j.val) 0 recv ok
  | .total _ => ∃ recv ok, e.kind = .shfl .idx (.bits 32 (prefixD L g d)) 31 31 recv ok
  | .vote _ => ∃ b, e.kind = .vote (2 ^ 32 - 1) (votePred p L g d) b
  | .pre _ => ∃ recv ok,
      e.kind = .shfl .idx (.bits 32 (prefixD L g d)) (truncBits 32 (addi (popc d.bal) (-1))).toNat
        31 recv ok
  | .tiles _ => ∃ recv ok,
      e.kind = .shfl .idx (.bits 32 d.tl) (truncBits 32 (popc d.bal)).toNat 31 recv ok
  | .ready st => ∃ ok, e.kind = .wait (readyLoc L g st) 0 ok true .cta
  | .store _ _ => isStore e = true
  | .commit _ => e.kind = .bulkCommit
  | .drain st => e.kind = .bulkWait .read (if st = 0 then 1 else 0)
  | .free st => e.kind = .arrive (freeLoc L g st) 0 1 true .cta
  | .exit _ => e.kind = .exit

/-- The kind of value a site expects back (Flow-free). -/
inductive RetKind where
  | none
  | word (w : Nat)
  deriving DecidableEq

/-- Whether `e` returns a value accepted by `k`. -/
@[expose] def RetKind.accepts (k : RetKind) (e : Event) : Prop :=
  match k with
  | .none => True
  | .word w =>
    match e.kind with
    | .rd _ bs =>
      match rebuild 3 bs with
      | .ok (.bits w' _) => w' = w
      | .ok _ => False
      | .error _ => True
    | .shfl _ _ _ _ (.bits w' _) _ => w' = w
    | .shfl .. => False
    | _ => True

/-- The kind of value each site returns: a 32-bit word at a load or shuffle. -/
@[expose] def ret (d : D) : RetKind :=
  match d.site with
  | .word _ | .q0 | .q1 | .down _ | .up _ _ | .total _ | .pre _ | .tiles _ => .word 32
  | _ => .none

/-- The machine stops (`some none`) iff the returned value is not a 32-bit word. -/
theorem stop_iff {p : Params} {L : Launch} {g : Nat} (d : D) {e : Event}
    (hev : Ev p L g d e) :
    (code p L g).next d e = some none ↔ ¬ (ret d).accepts e := by
  cases hs : d.site with
  | start | store _ _ | drain _ | exit _ =>
    simp [code, succ, ret, RetKind.accepts, hs]
  | commit st | free st =>
    cases st using Fin.cases with
    | zero => simp [code, succ, ret, RetKind.accepts, hs]
    | succ st =>
      cases st using Fin.cases with
      | zero => simp [code, succ, ret, RetKind.accepts, hs]
      | succ st => exact Fin.elim0 st
  | vote _ | ready _ =>
    simp only [Ev, hs] at hev
    obtain ⟨_, h⟩ := hev
    simp [code, succ, ret, RetKind.accepts, hs, h]
  | word k =>
    simp only [Ev, hs] at hev
    rcases hev with ⟨bs, hk⟩ | ⟨f, hk⟩
    · simp only [code, succ, ret, RetKind.accepts, hs, hk]
      cases hr : rebuild 3 bs with
      | error _ => simp
      | ok v => cases v with
        | bits w x => by_cases hw : w = 32 <;> simp [word32, hw]
        | _ => simp [word32]
    · simp [code, succ, ret, RetKind.accepts, hs, hk]
  | q0 | q1 =>
    simp only [Ev, hs] at hev
    rcases hev with ⟨bs, hk⟩ | ⟨f, hk⟩
    · simp only [code, succ, ret, RetKind.accepts, hs, hk]
      cases hr : rebuild 3 bs with
      | error _ => simp
      | ok v => cases v with
        | bits w x => by_cases hw : w = 32 <;> simp [word32, hw]
        | _ => simp [word32]
    · simp [code, succ, ret, RetKind.accepts, hs, hk]
  | down k | up k j | total k | pre late =>
    simp only [Ev, hs] at hev
    rcases hev with ⟨v, ok, hk⟩
    simp only [code, succ, ret, RetKind.accepts, hs, hk]
    cases v with
    | bits w x => by_cases hw : w = 32 <;> simp [word32, hw]
    | _ => simp [word32]
  | tiles late =>
    simp only [Ev, hs] at hev
    rcases hev with ⟨v, ok, hk⟩
    simp only [code, succ, ret, RetKind.accepts, hs, hk]
    cases v with
    | bits w x =>
      by_cases hw : w = 32
      · subst hw; cases late
        · simp only [Bool.false_eq_true, ↓reduceIte, afterTiles, iff_false, not_true_eq_false]
          split_ifs <;> simp
        · simp
      · simp [hw]
    | _ => simp

end
end PTX.Kernels.TmlFa4Fwd.Proof.Epilogue

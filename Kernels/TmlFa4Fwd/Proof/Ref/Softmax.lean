-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Assumptions
public import Kernels.TmlFa4Fwd.Proof.Contracts
public import Kernels.TmlFa4Fwd.Proof.Lib.Arith32
public import Kernels.TmlFa4Fwd.Proof.Lib.Fold
public import Lemmas.V5.Core.Values
public import Lemmas.V5.Machine
public import Kernels.TmlFa4Fwd.Proof.Ref.SoftOps

public section

/-! # Pure-PCC v5.3 softmax site machines (`Ref/Softmax.lean`)

Warps 0 to 7 (two stages of 128 rows, one row per thread) run from `setmaxnreg` (pc 3102) to `ret`
(pc 9205). Defines the control machine `Control.code` and the data machine `Data.code` as
`PTX.V5.SiteMachine .deferred kernel Assumptions.all L g`, with semantic register anchors extracted
from `Decoded.kernel` (`AtD`), `SiteMachine.Over` and `SiteMachine.Erases` between `Data.code`
and `Control.code`, the event-shape table `Ev`, and the ghost ledger `cls` / `MC`. Zero
`Lemmas.Flow` imports, zero `Cert` imports, zero `factsFrom` / `Ref.Live`, zero raw numeric
register tuples. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax
open PTX PTX.V5 PTX.V5.Core PTX.Kernels.TmlFa4Fwd.Proof.Arith32
open PTX.Kernels.TmlFa4Fwd.Proof.Epilogue (Scan)

noncomputable section

/-! ### Semantic register extractors from `Decoded.kernel` -/

/-- First destination register of the instruction at `pc`. -/
@[expose] def dstAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .move m => match m.dsts with | some r :: _ => r | _ => 0
    | .int i => match i.dsts with | some r :: _ => r | _ => 0
    | .warp w => match w.dsts with | some r :: _ => r | _ => 0
    | .mem m => match m.dsts with | some r :: _ => r | _ => 0
    | .float f => match f.dsts with | some r :: _ => r | _ => 0
    | .cvt c => c.d
    | .addr (.cvta _ _ _ d _) => d
    | .addr (.mapa _ _ d _ _) => d
    | .addr (.isspacep _ d _) => d
    | .addr (.getctarank _ _ d _) => d
    | .mbarWait r .. => r
    | _ => 0
  | none => 0

/-- Second destination register of the instruction at `pc`. -/
@[expose] def dst1At (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .move m => (m.dsts[1]?).join.getD 0
    | .mem m => (m.dsts[1]?).join.getD 0
    | .warp w => (w.dsts[1]?).join.getD 0
    | _ => 0
  | none => 0

/-- `i`-th destination register of a `tcgen05.ld` instruction at `pc`. -/
@[expose] def tcDstAt (pc i : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .tcLd ds .. => ds.getD i 0
    | _ => 0
  | none => 0

/-! ### Shared 32-bit scheduler and softmax arithmetic -/

abbrev ori (x : BitVec 64) (n : Int) : BitVec 64 := r32 x ||| i32 n
abbrev neg32z (x : BitVec 64) : BitVec 64 := truncBits 32 (0 - r32 x)
abbrev maxi (x : BitVec 64) (n : Int) : BitVec 64 := max32 x (i32 n)
abbrev w32 (x : BitVec 64) : Value := .bits 32 x
abbrev sbW (L : Launch) : BitVec 64 := BitVec.ofNat 64 L.sharedBase
abbrev ctaW (L : Launch) (g : Nat) : BitVec 64 := BitVec.ofNat 64 (g / L.block)
abbrev laneW (L : Launch) (g : Nat) : BitVec 64 := truncBits 32 (BitVec.ofNat 64 (laneOf L g))
abbrev paramW (n : Nat) : BitVec 64 := truncBits 32 (BitVec.ofNat 64 n)
abbrev headsW (p : Params) : BitVec 64 := paramW p.heads

@[expose] def Scan.late : Scan → Bool
  | .second | .loop2 => true
  | _ => false

@[expose] def loopOf (late : Bool) : Scan := if late then .loop2 else .loop

@[expose] def batchOf (p : Params) (late : Bool) : BitVec 64 :=
  if late then paramW p.batch else BitVec.ofNat 64 p.batch

@[expose] def tilesOf (dn w : BitVec 64) : BitVec 64 :=
  let r := sub32 dn w
  let s := add32 r (shru (shrs r 31) 24)
  add32 (shrs s 8)
    (sel (scmpi .gt .s r (-1) && scmp .ne .b r (andi s (-256))) (i32 1) (i32 0))

@[expose] def ceil128 (x : BitVec 64) : BitVec 64 :=
  let s := add32 x (shru (shrs x 31) 25)
  add32 (shrs s 7)
    (sel (scmpi .gt .s x (-1) && scmp .ne .b x (andi s (-128))) (i32 1) (i32 0))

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

@[expose] def skipFirst (p : Params) (L : Launch) (g : Nat) : Bool :=
  !(scmpi .ne .b (laneW L g) 31 && scmp .lt .s (laneW L g) (BitVec.ofNat 64 p.batch))

abbrev reqOf (L : Launch) (g : Nat) (grp : BitVec 64) : BitVec 64 :=
  add32 (addi grp 31) (laneW L g)

@[expose] def skipLoop (p : Params) (L : Launch) (g : Nat) (late : Bool) (grp : BitVec 64) :
    Bool :=
  scmpi .eq .b (laneW L g) 31 || scmp .ge .s (reqOf L g grp) (batchOf p late)

/-- The warp index of the thread, and whether its warp is in the second stage. -/
abbrev warpW (L : Launch) (g : Nat) : BitVec 64 := BitVec.ofNat 64 (g % L.block / 32)
abbrev stg (L : Launch) (g : Nat) : Bool := scmpi .gt .s (warpW L g) 3
abbrev tidW (L : Launch) (g : Nat) : BitVec 64 :=
  truncBits 32 (BitVec.ofNat 64 ((L.tidOf g).get .x))

abbrev sel16 (c : Bool) : BitVec 64 :=
  truncBits 16
    (if c = true then truncBits 16 (BitVec.ofInt 64 1) else truncBits 16 (BitVec.ofInt 64 0))

abbrev sbS (L : Launch) (g : Nat) : BitVec 64 :=
  add32 (sbW L) (BitVec.ofNat 64 ((sel16 (stg L g)).toNat * 8))

abbrev sbSi (L : Launch) (g : Nat) (n : Int) : Value := .bits 32 (addi (sbS L g) n)

abbrev tmS (L : Launch) (g : Nat) : BitVec 64 :=
  or32 (sel (stg L g) (i32 128) (i32 0)) (andi (shl (tidW L g) 16) 6291456)

abbrev rowSb (L : Launch) (g : Nat) : BitVec 64 := add32 (sbW L) (andi (shl (tidW L g) 7) 16256)
abbrev bOff (L : Launch) (g : Nat) : BitVec 64 := sel (stg L g) (i32 32768) (i32 0)
abbrev swz (x : BitVec 64) : BitVec 64 := xor32 (andi (shru x 3) 112) x
abbrev bAddr (L : Launch) (g : Nat) (n : Int) : BitVec 64 :=
  swz (addi (add32 (rowSb L g) (bOff L g)) n)

@[expose] def bOffs : List Int :=
  [183408, 183392, 183376, 183360, 183344, 183328, 183312, 167024, 167008, 166992, 166976,
    166960, 166944, 166928]

abbrev bAddr0 (L : Launch) (g : Nat) : BitVec 64 :=
  add32 (swz (addi (rowSb L g) 166912)) (bOff L g)

abbrev nbW (L : Launch) (g : Nat) : BitVec 64 :=
  addi (add32 (sub32 (warpW L g) (andi (add32 (warpW L g)
    (shru (shrs (warpW L g) 31) 30)) (-4))) (sel (stg L g) (i32 4) (i32 0))) 3

abbrev statA (L : Launch) (g : Nat) : BitVec 64 :=
  add32 (sbW L) (shl (or32 (sel (stg L g) (i32 128) (i32 0)) (andi (tidW L g) 127)) 2)

/-- The stage's barrier offset from the shared base (8 in stage 1, 0 in stage 0). -/
@[expose] def stS (L : Launch) (g : Nat) : Nat := if stg L g then 8 else 0

/-- The stage's barrier at offset `o` from its base. -/
@[expose] def bl (L : Launch) (g o : Nat) : Loc :=
  ⟨.shared, g / L.block, L.sharedBase + (stS L g + o)⟩

/-- The CTA index as `%ctaid.x` reads it in pass `late`. -/
abbrev ctaOf (L : Launch) (g : Nat) (_late : Bool) : BitVec 64 :=
  truncBits 32 (BitVec.ofNat 64 ((L.ctaidOf (g / L.block)).get .x))

/-! ### Persistent scheduler scan state -/

/-- The persistent scheduler scan words (exact mirror of `Epilogue.D` fields). -/
structure ScanD where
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

@[expose] def tlOf (p : Params) (L : Launch) (g : Nat) (k : Scan) (c : ScanD)
    (x : BitVec 64) : BitVec 64 :=
  match k with
  | .first | .second => sel (skipFirst p L g) (i32 0) (tilesOf x c.w)
  | .loop => sel (skipLoop p L g false c.grp) (i32 0) (tilesOf x c.w)
  | .loop2 => sel (skipLoop p L g true c.grp) (i32 0) (tilesOf x c.w)

abbrev prefixD (L : Launch) (g : Nat) (c : ScanD) : BitVec 64 :=
  prefixOf (laneW L g) c.tl c.u1 c.u2 c.u4 c.u8 c.u16

abbrev chosen (c : ScanD) : BitVec 64 := add32 (popc c.bal) c.gx

/-- The chosen request's coordinates and division operands. -/
structure Coords where
  row : BitVec 64
  n1 : BitVec 64
  d1 : BitVec 64
  n2 : BitVec 64
  d2 : BitVec 64

@[expose] def coords (p : Params) (L : Launch) (g : Nat) (c : ScanD) : Coords :=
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
  let r1471 := sel
    (scmp .eq .b r1463 (mul32 r1467 r1468) || scmpi .gt .s (xor32 r1467 r1463) (-1))
    (i32 (-1)) (i32 0)
  ⟨addi (shl (add32 (sub32 c.nt r1468) r1471) 8) 256, r1445, r1456, r1463, r1467⟩

@[expose] def rowOff (p : Params) (L : Launch) (g : Nat) (c : ScanD) : BitVec 64 :=
  let co := coords p L g c
  let q := sdiv co.n2 co.d2
  add32 (sub32 c.nt q)
    (sel (scmp .eq .b co.n2 (mul32 co.d2 q) || scmpi .gt .s (xor32 co.d2 co.n2) (-1))
      (i32 (-1)) (i32 0))

/-! ### Sites and program counters -/

@[expose] def Rd.pc (r : Rd) (a b c : Nat) : Nat :=
  match r with | .first => a | .bias => b | .plain => c

@[expose] def Site.pc : Site → Nat
  | .setmax => 3102
  | .bar1 => 3103
  | .word k => match k with | .first => 3110 | .loop => 3169 | .second => 7621 | .loop2 => 7677
  | .down k => match k with | .first => 3111 | .loop => 3171 | .second => 7622 | .loop2 => 7679
  | .up k j => match k with
    | .first => 3130 + 4 * j.val | .loop => 3192 + 3 * j.val
    | .second => 7642 + 3 * j.val | .loop2 => 7700 + 3 * j.val
  | .total k => match k with | .first => 3150 | .loop => 3207 | .second => 7657 | .loop2 => 7715
  | .vote l => if l then 7726 else 3220
  | .pre l => if l then 7731 else 3227
  | .tiles l => if l then 7732 else 3231
  | .q0 => 3369
  | .q1 => 3370
  | .uk => 3373
  | .wq => 3420
  | .ws r => r.pc 3425 5109 6676
  | .sld r c => r.pc 3428 5112 6679 + (match r with
      | .first => [0, 18, 35, 53] | _ => [0, 17, 34, 51]).getD c.val 0
  | .sldw c => 6679 + [0, 17, 34, 51].getD c.val 0
  | .wb b => if b then 5181 else 3498
  | .bld b c => (if b then 5189 else 3501) + 5 * c.val
  | .fence b => if b then 5269 else 3581
  | .bsync b => if b then 5271 else 3583
  | .barr b => if b then 5278 else 3590
  | .stat pl => if pl then 6890 else 5682
  | .narr r => r.pc 4397 5683 6891
  | .pst r q => r.pc 4826 6508 7416 + [0, 9, 18, r.pc 30 33 30].getD q.val 0
  | .pwst r k => r.pc 4845 6527 7435 + r.pc 12 15 12 * k.val
  | .parr r => r.pc 4847 6532 7437
  | .pws r => r.pc 4858 6543 7448
  | .pel r => r.pc 4859 6544 7449
  | .parr2 r => r.pc 4867 6552 7457
  | .pwend r => r.pc 4874 6558 7463
  | .fin k => 7614 + k.val
  | .finarr => 7616
  | .wend _ => 7738
  | .barEnd _ => 7741
  | .exit _ => 9205

@[expose] def Site.first : Site → Bool
  | .sldw _ => false
  | _ => true

@[expose] def Site.delayed : Site → Bool
  | .pst .first 0 | .pst .bias 0 => true
  | _ => false

abbrev rdOf (b : Bool) : Rd := if b then .bias else .first

@[expose] def afterLoads : Rd → Site
  | .first => .wb false
  | .bias => .wb true
  | .plain => .stat true

@[expose] def pstNext (r : Rd) : Fin 4 → Site
  | 0 => .pst r 1
  | 1 => .pst r 2
  | 2 => .pwst r 0
  | 3 => .pwst r 1

@[expose] def pollOff : Site → Nat
  | .wq | .pwend _ | .wend _ => 192
  | .ws _ => 80
  | .wb _ => 320
  | _ => 0

@[expose] def arrOff : Site → Nat
  | .barr _ => 336
  | .parr _ => 96
  | .parr2 _ => 112
  | _ => 0

/-! ### Data-plane helpers (Flow-free) -/

@[expose] def fl32 (v : Value) : Option ℝ :=
  match v with
  | .float .f32 x => some x
  | _ => none

@[expose] def flAll (vals : List Value) : Option (Nat → ℝ) :=
  if vals.all fun v => (fl32 v).isSome then
    some fun i => (fl32 (vals.getD i (.pred false))).getD 0
  else none

/-- A `bf16` payload or the masked pattern `0xFF80`. -/
@[expose] def bfMaskedElem : Value → Bool
  | .float f _ => decide (f = .bf16)
  | .bits w x => w == 16 && x == BitVec.ofNat 64 0xFF80
  | _ => false

/-- A 32-bit bias word: two `bf16` payloads or masked `0xFF80` halves. -/
@[expose] def biasOk : Value → Bool
  | .pair a b => bfMaskedElem a && bfMaskedElem b
  | .bits w x =>
    w == 32 &&
    bfMaskedElem (.bits 16 (truncBits 16 x)) &&
    bfMaskedElem (.bits 16 (truncBits 16 (x >>> 16)))
  | _ => false

@[expose] def maskedReal : Value → Option ℝ
  | .float _ x => some x
  | _ => none

@[expose] def halfOf (ws : List Value) (i : Nat) : Option ℝ :=
  let pr := splitValue 32 (ws.getD (i / 2) (.pred false))
  if i % 2 = 0 then maskedReal pr.1 else maskedReal pr.2

abbrev hv16 (b : Bool) (r : ℝ) : Value :=
  if b = true then .float .bf16 r else .bits 16 (BitVec.ofNat 64 0xFF80)

abbrev ninf32 : Value := .bits 32 (BitVec.ofNat 64 4286578688)

@[expose] def scl (p : Params) : ℚ := (f32Value p.scaleLog2Bits).getD 0
@[expose] def s14 (p : Params) : ℚ := (f32Value p.invScaleBits).getD 0
abbrev negS (p : Params) : Value := .float .f32 ((-scl p : ℚ) : ℝ)

@[expose] def mshift (k : Nat) (m : BitVec 64) : BitVec 64 :=
  let s := sub32 (i32 (32 * (k + 1))) m
  if compare .gt .s 32 (r32 s) (i32 0) = true then r32 s else i32 0

@[expose] def mword (k : Nat) (m : BitVec 64) : BitVec 64 :=
  if (r32 (mshift k m)).toNat ≥ 32 then 0 else r32 (i32 (-1)) >>> (r32 (mshift k m)).toNat

@[expose] def mkeep0 (k : Nat) (m : BitVec 64) : Bool :=
  compare .ne .b 32 (r32 (andi (mword k m) 1)) (i32 0)

@[expose] def mdrop (k : Nat) (m : BitVec 64) (i : Nat) : Bool :=
  compare .eq .b 32 (r32 (andi (mword k m) (2 ^ i))) (i32 0)

@[expose] def mdrop31 (k : Nat) (m : BitVec 64) : Bool :=
  compare .gt .s 32 (r32 (mword k m)) (i32 (-1))

@[expose] def mre (k : Nat) (m : BitVec 64) (i : Nat) (x : EReal) : EReal :=
  if i = 0 then (if mkeep0 k m = true then x else ⊥)
  else if i < 31 then (if mdrop k m i = true then ⊥ else x)
  else if mdrop31 k m = true then ⊥ else x

@[expose] def bpe (bf : Nat → Bool) (sc : Nat → ℝ) (n : Nat) : EReal :=
  if bf n = true then (sc n : EReal) else ⊥

@[expose] def foldM (m : BitVec 64) (sc : Nat → EReal) : EReal :=
  foldB ⊥ (fun i => mre (i / 32) m (i % 32) (sc i))

@[expose] def finE (x : EReal) : Bool := decide (x ≠ ⊥)

@[expose] def probability (p : Params) (M x : EReal) : ℝ :=
  if x = ⊥ then 0 else Real.rpow 2 (x.toReal * (scl p : ℝ) + M.toReal * -(scl p : ℝ))

/-! ### Control and Data state structures -/

namespace Control

/-- Control-plane state fields: scan, request length, loop counters, barrier parities. -/
structure V where
  sc : ScanD := {}
  ukw : BitVec 64 := 0
  nb : BitVec 64 := 0
  bt : BitVec 64 := 0
  bpar : BitVec 64 := 0
  spar : BitVec 64 := 0
  ppar : BitVec 64 := 0
  pl : BitVec 64 := 0

/-- Control-plane abstract state. -/
structure D where
  site : Site
  v : V
  k : Fin 4 := 0
  acc : List Value := []

abbrev D.mk' (s : Site) (v : V) : D := ⟨s, v, 0, []⟩
abbrev D.ite (c : Bool) (a b : D) : D := if c = true then a else b

@[expose] def r165 (p : Params) (L : Launch) (g : Nat) (v : V) : BitVec 64 :=
  addi (add32 (add32 (shl (rowOff p L g v.sc) 8) v.ukw) (sub32 v.sc.c0 v.sc.c1)) 256

@[expose] def r166 (p : Params) (L : Launch) (g : Nat) (v : V) : BitVec 64 :=
  min32 (ceil128 v.ukw) (ceil128 (r165 p L g v))

@[expose] def r1808 (p : Params) (L : Launch) (g : Nat) (v : V) : BitVec 64 :=
  shl (or32 (shl (rowOff p L g v.sc) 1) (sel (stg L g) (i32 1) (i32 0))) 7

@[expose] def r168 (p : Params) (L : Launch) (g : Nat) (v : V) : BitVec 64 :=
  addi (sub32 (r166 p L g v) (min32 (ceil128 v.ukw)
    (ceil128 (addi (add32 (add32 (r1808 p L g v) v.ukw) (sub32 v.sc.c0 v.sc.c1)) 128)))) 10

@[expose] def r169 (p : Params) (L : Launch) (g : Nat) (v : V) : BitVec 64 :=
  addi (r166 p L g v) (-1)

@[expose] def r299 (p : Params) (L : Launch) (g : Nat) (v : V) : BitVec 64 :=
  maxi (sub32 (r166 p L g v) (min32 (r168 p L g v) (r166 p L g v))) 0

@[expose] def r301 (p : Params) (L : Launch) (g : Nat) (v : V) : BitVec 64 :=
  let x := addi (r165 p L g v) (-256)
  let s := add32 x (shru (shrs x 31) 25)
  maxi (add32 (shrs s 7) (sel (scmpi .lt .s x 0 && scmp .ne .b x (andi s (-128)))
    (i32 (-1)) (i32 0))) 0

@[expose] def r431 (p : Params) (L : Launch) (g : Nat) (v : V) : BitVec 64 :=
  min32 (r169 p L g v) (r299 p L g v)

@[expose] def word32 (v : Value) (f : BitVec 64 → D) : Option (Option D) :=
  match v with
  | .bits 32 x => some (some (f x))
  | _ => some none

abbrev scAt (d : D) (s : Site) (f : ScanD → ScanD) : D :=
  D.mk' s { d.v with sc := f d.v.sc }

@[expose] def scanExit (p : Params) (late : Bool) (d : D) (gx cur : BitVec 64) : D :=
  D.ite (scmp .ge .s gx (batchOf p late))
    (D.mk' (.wend late) (if late then d.v else { d.v with ppar := i32 1 }))
    (scAt d (.vote late) fun c => { c with gx := gx, cur := cur })

@[expose] def loopHead (p : Params) (L : Launch) (g : Nat) (late : Bool) (d : D)
    (grp acc : BitVec 64) : D :=
  D.ite (scmp .ge .s (addi grp 31) (batchOf p late))
    (scanExit p late d (min32 (addi grp 31) (batchOf p late)) (addi (ctaOf L g late) 1))
    (D.ite (scmp .gt .s (reqOf L g grp) (batchOf p late))
      (scAt d (.down (loopOf late)) fun c => { c with grp := grp, acc := acc, w := i32 0 })
      (scAt d (.word (loopOf late)) fun c => { c with grp := grp, acc := acc }))

@[expose] def afterTotal (p : Params) (L : Launch) (g : Nat) (k : Scan) (d : D)
    (x : BitVec 64) : D :=
  let d := scAt d d.site fun c => { c with tot := x }
  match k with
  | .first =>
    D.ite (scmp .gt .s (mul32 x (headsW p)) (ctaOf L g false))
      (scanExit p false d (i32 0) (mul32 x (headsW p)))
      (loopHead p L g false d (i32 0) (mul32 x (headsW p)))
  | .second =>
    D.ite (scmp .gt .s (mul32 x (headsW p)) (ctaOf L g true))
      (scanExit p true d (i32 0) (mul32 x (headsW p)))
      (loopHead p L g true d (i32 0) (mul32 x (headsW p)))
  | .loop =>
    D.ite (scmp .le .s (mad32 x (headsW p) d.v.sc.acc) (ctaOf L g false))
      (loopHead p L g false d (min32 (addi d.v.sc.grp 31) (batchOf p false))
        (mad32 x (headsW p) d.v.sc.acc))
      (scanExit p false d (min32 (addi d.v.sc.grp 31) (batchOf p false))
        (mad32 x (headsW p) d.v.sc.acc))
  | .loop2 =>
    D.ite (scmp .le .s (mad32 x (headsW p) d.v.sc.acc) (ctaOf L g true))
      (loopHead p L g true d (min32 (addi d.v.sc.grp 31) (batchOf p true))
        (mad32 x (headsW p) d.v.sc.acc))
      (scanExit p true d (min32 (addi d.v.sc.grp 31) (batchOf p true))
        (mad32 x (headsW p) d.v.sc.acc))

@[expose] def afterTiles (p : Params) (L : Launch) (g : Nat) (d : D) (x : BitVec 64) : Option D :=
  let d := scAt d d.site fun c => { c with nt := x }
  let co := coords p L g d.v.sc
  if divOk co.n1 co.d1 then
    if divOk co.n2 co.d2 then
      some (D.ite (scmp .lt .s (chosen d.v.sc) (paramW p.batch)) (D.mk' .q0 d.v)
        (D.mk' (.wend false) { d.v with ppar := i32 1 }))
    else none
  else none

@[expose] def passStart (p : Params) (L : Launch) (g : Nat) (late : Bool) (d : D) : D :=
  let k : Scan := if late then .second else .first
  D.ite (scmp .gt .s (laneW L g) (if late then paramW p.batch else BitVec.ofNat 64 p.batch))
    (scAt d (.down k) fun c => { c with w := i32 0 }) (D.mk' (.word k) d.v)

@[expose] def plainEntry (p : Params) (L : Launch) (g : Nat) (v : V) : D :=
  D.ite (scmpi .lt .s (r431 p L g v) 1) (D.mk' (.fin 0) v)
    (D.mk' (.ws .plain) { v with pl := neg32z (r431 p L g v) })

@[expose] def afterFirst (p : Params) (L : Launch) (g : Nat) (d : D) : D :=
  let v := { d.v with ppar := i32 1, spar := i32 1 }
  D.ite (scmpi .lt .s (sub32 (r169 p L g d.v) (r299 p L g d.v)) 1) (plainEntry p L g v)
    (D.mk' (.ws .bias) { v with
      nb := sub32 (r299 p L g d.v) (r166 p L g d.v),
      bt := addi (r169 p L g d.v) (-1), bpar := i32 1 })

@[expose] def afterBias (p : Params) (L : Launch) (g : Nat) (d : D) : D :=
  let v := { d.v with
    ppar := xor32 d.v.ppar (i32 1), bpar := xor32 d.v.bpar (i32 1),
    spar := xor32 d.v.spar (i32 1), nb := addi d.v.nb 1 }
  D.ite (scmpi .ne .b (addi d.v.nb 1) (-1))
    (D.mk' (.ws .bias) { v with bt := addi d.v.bt (-1) })
    (plainEntry p L g v)

@[expose] def afterPlain (d : D) : D :=
  let v := { d.v with
    spar := xor32 d.v.spar (i32 1), ppar := xor32 d.v.ppar (i32 1), pl := addi d.v.pl 1 }
  D.ite (scmpi .ne .b (addi d.v.pl 1) 0) (D.mk' (.ws .plain) v) (D.mk' (.fin 0) v)

@[expose] def afterRound (p : Params) (L : Launch) (g : Nat) (d : D) : Rd → D
  | .first => afterFirst p L g d
  | .bias => afterBias p L g d
  | .plain => afterPlain d

/-- Control-plane successor transition function. -/
@[expose] def succ (p : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  let go (s : Site) : Option (Option D) := some (some (D.mk' s d.v))
  let poll (s : Site) : Option (Option D) :=
    match e.kind with
    | .wait _ _ ok _ _ => some (some (if ok then D.mk' s d.v else d))
    | _ => none
  match d.site with
  | .setmax => go .bar1
  | .bar1 => some (some (passStart p L g false d))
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
      if late then D.mk' (.tiles true) d.v
      else scAt d (.tiles false) fun c => { c with pv := mul32 x (headsW p) }
    | _ => none
  | .tiles late =>
    match e.kind with
    | .shfl _ _ _ _ v _ =>
      match v with
      | .bits 32 x =>
        if late then some (some (D.mk' (.wend true) d.v))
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
      | .ok v => word32 v fun x => D.mk' .wq { d.v with ukw := x }
      | .error _ => none
    | _ => none
  | .wq => poll (.ws .first)
  | .ws r => poll (.sld r 0)
  | .sld r c =>
    match e.kind with
    | .tc (.ld ..) =>
      match r with
      | .plain => some (some ⟨.sldw c, d.v, 1, []⟩)
      | r => some (some (D.mk' (if c.val = 3 then afterLoads r else .sld r (c + 1)) d.v))
    | _ => none
  | .sldw c =>
    if d.k = 1 then go (if c.val = 3 then .stat true else .sld .plain (c + 1))
    else some none
  | .wb b => poll (.bld b 0)
  | .bld b c =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok x =>
        if d.k.val < 3 then some (some { d with k := d.k + 1, acc := d.acc ++ [x] })
        else some (some (D.mk' (if c.val = 15 then .fence b else .bld b (c + 1)) d.v))
      | .error _ => none
    | _ => none
  | .fence b => go (.bsync b)
  | .bsync b =>
    some (some (D.ite (scmpi .ne .b (andi (tidW L g) 31) 0)
      (D.mk' (if b then .stat false else .narr .first) d.v) (D.mk' (.barr b) d.v)))
  | .barr b => go (if b then .stat false else .narr .first)
  | .stat pl => go (.narr (if pl then .plain else .bias))
  | .narr r => go (.pst r 0)
  | .pst .plain q => go (pstNext .plain q)
  | .pst r 0 => if d.k = 0 then some (some { d with k := 1 }) else go (.pst r 1)
  | .pst r q => go (pstNext r q)
  | .pwst r k => go (if k.val = 0 then .parr r else .pws r)
  | .parr r => go (.pst r 3)
  | .pws r => go (.pel r)
  | .pel r =>
    match e.kind with
    | .elect _ _ ld => go (if laneOf L g = ld then .parr2 r else .pwend r)
    | _ => none
  | .parr2 r => go (.pwend r)
  | .pwend r =>
    match e.kind with
    | .wait _ _ ok _ _ => some (some (if ok then afterRound p L g d r else d))
    | _ => none
  | .fin 0 => go (.fin 1)
  | .fin 1 => go .finarr
  | .finarr => some (some (passStart p L g true d))
  | .wend late => poll (.barEnd late)
  | .barEnd late => go (.exit late)
  | .exit _ => none

@[expose] def midOk : Site → Fin 4 → List Value → Prop
  | .bld _ _, k, acc => acc.length = k.val
  | .sldw _, k, acc => k = 1 ∧ acc = []
  | .pst .first 0, k, acc => k = 1 ∧ acc = []
  | .pst .bias 0, k, acc => k = 1 ∧ acc = []
  | _, _, _ => False

@[expose] def Inv (d : D) : Prop :=
  match d.site with
  | .bld _ _ => d.acc.length = d.k.val
  | _ => (d.k = 0 ∧ d.acc = [] ∧ d.site.first = true) ∨ midOk d.site d.k d.acc

/-! ### Semantic register predicates for `Control.AtD` -/

/-- Launch registers inherited from Startup and preserved throughout Softmax. -/
@[expose] def StartRegs (p : Params) (L : Launch) (g : Nat) (t : TState) : Prop :=
  t.regs (dstAt 35) = some (b32 (g % L.block / 32)) ∧
  t.regs (dstAt 133) = some (b32 (L.sharedBase + 192)) ∧
  t.regs (dstAt 174) = some (w32 (ctaW L g)) ∧
  t.regs (dstAt 131) = some (b32 (L.sharedBase + 208)) ∧
  t.regs (dstAt 25) = some (b32 L.sharedBase) ∧
  t.regs (dstAt 102) = some (b32 (L.sharedBase + 144)) ∧
  t.regs (dstAt 149) = some (b32 (L.sharedBase + 224)) ∧
  t.regs (dstAt 11) = some (b64 p.lseBase) ∧
  t.regs (dstAt 10) = some (b64 p.lseStride) ∧
  t.regs (dstAt 12) = some (b64 p.cuQBase) ∧
  t.regs (dstAt 13) = some (b64 p.usedKBase) ∧
  t.regs (dstAt 19) = some (b64 p.cuQBase)

/-- Partial-sum registers of a scan round (`up j` and `total`). -/
@[expose] def PartialRegs (L : Launch) (g : Nat) (c : ScanD)
    (p0 p1 p2 p3 pq : Nat) (t : TState) : Prop :=
  let s1 := ps1 (laneW L g) c.tl c.u1
  let s2 := psk (laneW L g) s1 c.u2 1
  let s3 := psk (laneW L g) s2 c.u4 3
  let s4 := psk (laneW L g) s3 c.u8 7
  t.regs (dstAt p0) = some (w32 s1) ∧
  t.regs (dstAt p1) = some (w32 s2) ∧
  t.regs (dstAt p2) = some (w32 s3) ∧
  t.regs (dstAt p3) = some (w32 s4) ∧
  t.regs (dstAt pq) = some (w32 (psk (laneW L g) s4 c.u16 15))

/-- Lane-predicate registers of a scan round's five `up` steps. -/
@[expose] def LanePredRegs (L : Launch) (g basePc : Nat) (t : TState) : Prop :=
  t.regs (dstAt basePc) = some (.pred (scmpi .gt .u (laneW L g) 15)) ∧
  t.regs (dstAt (basePc + 1)) = some (.pred (scmpi .gt .u (laneW L g) 7)) ∧
  t.regs (dstAt (basePc + 2)) = some (.pred (scmpi .gt .u (laneW L g) 3)) ∧
  t.regs (dstAt (basePc + 3)) = some (.pred (scmpi .gt .u (laneW L g) 1)) ∧
  t.regs (dstAt (basePc + 4)) = some (.pred (scmpi .eq .b (laneW L g) 0))

/-- Stage-invariant role registers live from request setup through all rounds. -/
@[expose] def StageRegs (L : Launch) (g : Nat) (t : TState) : Prop :=
  t.regs (dstAt 3286) = some (.pred (stg L g)) ∧
  t.regs (dstAt 3366) = some (.pred (scmpi .ne .b (andi (tidW L g) 31) 0)) ∧
  t.regs (dstAt 3287) = some (w32 (sel (stg L g) (i32 1) (i32 0))) ∧
  t.regs (dstAt 3290) = some (w32 (sbS L g)) ∧
  t.regs (dstAt 3291) = some (sbSi L g 80) ∧
  t.regs (dstAt 3292) = some (sbSi L g 320) ∧
  t.regs (dstAt 3302) = some (w32 (bAddr0 L g)) ∧
  t.regs (dstAt 3306) = some (w32 (tmS L g)) ∧
  t.regs (dstAt 3307) = some (w32 (ori (tmS L g) 64)) ∧
  t.regs (dstAt 3282) = some (w32 (nbW L g)) ∧
  (∀ i : Fin 14, t.regs (dstAt (3312 + 4 * i.val)) =
    some (w32 (bAddr L g (bOffs.getD i.val 0))))

/-- Tile registers live from `wq` through the first round (guarded by defining PC). -/
@[expose] def TileRegs (p : Params) (L : Launch) (g : Nat) (v : V) (pc : Nat) (t : TState) :
    Prop :=
  t.regs (dstAt 3371) = some (w32 (sub32 v.sc.c0 v.sc.c1)) ∧
  t.regs (dstAt 3373) = some (w32 v.ukw) ∧
  t.regs (dstAt 3387) = some (w32 (r165 p L g v)) ∧
  t.regs (dstAt 3398) = some (w32 (r166 p L g v)) ∧
  t.regs (dstAt 3417) = some (w32 (r168 p L g v)) ∧
  t.regs (dstAt 3401) = some (w32 (r1808 p L g v)) ∧
  t.regs (dstAt 3418) = some (sbSi L g 192) ∧
  t.regs (dstAt 3419) = some (w32 (i32 1)) ∧
  (3424 < pc →
    t.regs (dstAt 3423) = some (w32 (r169 p L g v)) ∧
    t.regs (dstAt 3424) = some (w32 (i32 0))) ∧
  (3445 < pc → t.regs (dstAt 3445) = some (w32 (ori (tmS L g) 32))) ∧
  (3480 < pc → t.regs (dstAt 3480) = some (w32 (ori (tmS L g) 96))) ∧
  (3582 < pc → t.regs (dstAt 3582) = some (w32 (sel (stg L g) (i32 12) (i32 11)))) ∧
  -- Written only on the lane-0 path of `bsync`, so required at `barr` alone.
  (pc = 3590 →
    t.regs (dstAt 3588) = some (w32 (sbS L g)) ∧
    t.regs (dstAt 3589) = some (w32 (i32 1))) ∧
  (3592 < pc → t.regs (dstAt 3592) = some (w32 (paramW p.scaleLog2Bits)))

/-- First-round P-part registers (guarded by defining PC). -/
@[expose] def P1Regs (p : Params) (L : Launch) (g : Nat) (pc : Nat) (t : TState) : Prop :=
  t.regs (dstAt 3596) =
    some (joinValue (w32 (paramW p.invScaleBits)) (w32 (paramW p.invScaleBits))) ∧
  t.regs (dstAt 3853) = some (w32 (sbS L g)) ∧
  t.regs (dstAt 3859) = some (w32 (ori (tmS L g) 64)) ∧
  t.regs (dstAt 3860) = some (w32 (ori (tmS L g) 112)) ∧
  t.regs (dstAt 3861) = some (w32 (ori (tmS L g) 96)) ∧
  t.regs (dstAt 3862) = some (w32 (ori (tmS L g) 80)) ∧
  (4846 < pc → t.regs (dstAt 4846) = some (w32 (i32 1))) ∧
  -- Written only by the elected lane, so required at `parr2` alone (not at `pwend`).
  (pc = 4867 →
    t.regs (dstAt 4865) = some (w32 (sbS L g)) ∧
    t.regs (dstAt 4866) = some (w32 (i32 1))) ∧
  (4873 < pc →
    t.regs (dstAt 4872) = some (sbSi L g 192) ∧
    t.regs (dstAt 4873) = some (w32 (i32 0)))

/-- Bias-round control registers (guarded by defining PC). -/
@[expose] def BiasRegs (p : Params) (L : Launch) (g : Nat) (v : V) (pc : Nat) (t : TState) :
    Prop :=
  t.regs (dstAt 5032) = some (.pred (stg L g)) ∧
  t.regs (dstAt 5103) = some (.pred (scmpi .ne .b (andi (tidW L g) 31) 0)) ∧
  t.regs (dstAt 5008) = some (w32 (r299 p L g v)) ∧
  t.regs (dstAt 5026) = some (w32 (r301 p L g v)) ∧
  t.regs (dstAt 5108) = some (sbSi L g 80) ∧
  t.regs (dstAt 5037) = some (w32 (tmS L g)) ∧
  t.regs (dstAt 5038) = some (w32 (ori (tmS L g) 96)) ∧
  t.regs (dstAt 5039) = some (w32 (ori (tmS L g) 32)) ∧
  t.regs (dstAt 5040) = some (w32 (ori (tmS L g) 64)) ∧
  t.regs (dstAt 5043) = some (w32 (rowSb L g)) ∧
  t.regs (dstAt 5044) = some (w32 (bOff L g)) ∧
  t.regs (dstAt 5107) = some (w32 (sbS L g)) ∧
  t.regs (dstAt 5025) = some (w32 v.nb) ∧
  t.regs (dstAt 5028) = some (w32 v.bt) ∧
  t.regs (dstAt 5029) = some (w32 v.bpar) ∧
  t.regs (dstAt 5023) = some (w32 v.spar) ∧
  t.regs (dstAt 5022) = some (w32 v.ppar) ∧
  t.regs (dstAt 3592) = some (w32 (paramW p.scaleLog2Bits)) ∧
  t.regs (dstAt 3596) =
    some (joinValue (w32 (paramW p.invScaleBits)) (w32 (paramW p.invScaleBits))) ∧
  (∀ i : Fin 14, t.regs (dstAt (5049 + 4 * i.val)) =
    some (w32 (bAddr L g (bOffs.getD i.val 0)))) ∧
  (5180 < pc → t.regs (dstAt 5180) = some (sbSi L g 320)) ∧
  (5188 < pc → t.regs (dstAt 5188) = some (w32 (bAddr0 L g))) ∧
  (5270 < pc → t.regs (dstAt 5270) = some (w32 (sel (stg L g) (i32 12) (i32 11)))) ∧
  -- Written only on the lane-0 path of `bsync`, so required at `barr` alone.
  (pc = 5278 →
    t.regs (dstAt 5276) = some (w32 (sbS L g)) ∧
    t.regs (dstAt 5277) = some (w32 (i32 1))) ∧
  (5535 < pc → t.regs (dstAt 5535) = some (.pred (scmp .lt .u v.bt (r301 p L g v)))) ∧
  (5681 < pc →
    t.regs (dstAt 5675) = some (.pred (stg L g)) ∧
    t.regs (dstAt 5681) = some (w32 (statA L g))) ∧
  (6307 < pc →
    t.regs (dstAt 6304) = some (w32 (ori (tmS L g) 64)) ∧
    t.regs (dstAt 6305) = some (w32 (ori (tmS L g) 112)) ∧
    t.regs (dstAt 6306) = some (w32 (ori (tmS L g) 96)) ∧
    t.regs (dstAt 6307) = some (w32 (ori (tmS L g) 80))) ∧
  (6531 < pc →
    t.regs (dstAt 6530) = some (w32 (sbS L g)) ∧
    t.regs (dstAt 6531) = some (w32 (i32 1))) ∧
  -- Written only by the elected lane, so required at `parr2` alone (not at `pwend`).
  (pc = 6552 →
    t.regs (dstAt 6550) = some (w32 (sbS L g)) ∧
    t.regs (dstAt 6551) = some (w32 (i32 1))) ∧
  (6557 < pc → t.regs (dstAt 6557) = some (sbSi L g 192))

/-- Plain-round control registers (guarded by defining PC). -/
@[expose] def PlainRegs (p : Params) (L : Launch) (g : Nat) (v : V) (pc : Nat) (t : TState) :
    Prop :=
  t.regs (dstAt 6675) = some (sbSi L g 80) ∧
  t.regs (dstAt 6662) = some (w32 (sel (stg L g) (i32 128) (i32 0))) ∧
  t.regs (dstAt 6663) = some (w32 (tidW L g)) ∧
  t.regs (dstAt 6666) = some (w32 (tmS L g)) ∧
  t.regs (dstAt 6667) = some (w32 (ori (tmS L g) 96)) ∧
  t.regs (dstAt 6668) = some (w32 (ori (tmS L g) 32)) ∧
  t.regs (dstAt 6669) = some (w32 (ori (tmS L g) 64)) ∧
  t.regs (dstAt 6670) = some (w32 (ori (tmS L g) 112)) ∧
  t.regs (dstAt 6671) = some (w32 (ori (tmS L g) 80)) ∧
  t.regs (dstAt 6674) = some (w32 (sbS L g)) ∧
  t.regs (dstAt 6658) = some (w32 (paramW p.scaleLog2Bits)) ∧
  t.regs (dstAt 6659) =
    some (joinValue (w32 (paramW p.scaleLog2Bits)) (w32 (paramW p.scaleLog2Bits))) ∧
  t.regs (dstAt 5023) = some (w32 v.spar) ∧
  t.regs (dstAt 6657) = some (w32 v.pl) ∧
  t.regs (dstAt 5022) = some (w32 v.ppar) ∧
  (6889 < pc → t.regs (dstAt 6889) = some (w32 (statA L g))) ∧
  (7436 < pc → t.regs (dstAt 7436) = some (w32 (i32 1))) ∧
  -- Written only by the elected lane, so required at `parr2` alone (not at `pwend`).
  (pc = 7457 →
    t.regs (dstAt 7455) = some (w32 (sbS L g)) ∧
    t.regs (dstAt 7456) = some (w32 (i32 1))) ∧
  (7462 < pc → t.regs (dstAt 7462) = some (sbSi L g 192))

/-- Site-specific control registers at `d : Control.D`. -/
@[expose] def SiteRegs (p : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  let v := d.v
  let c := v.sc
  match d.site with
  | .setmax | .bar1 =>
    t.regs (dstAt 3101) = some (b32 p.batch)
  | .word .first =>
    t.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
    t.regs (dstAt 3101) = some (b32 p.batch) ∧
    t.regs (dstAt 3109) = some (addrU p.cuQBase (laneW L g))
  | .down .first =>
    t.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
    t.regs (dstAt 3101) = some (b32 p.batch) ∧
    t.regs (dstAt 3106) = some (w32 c.w)
  | .up .first j =>
    t.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
    t.regs (dstAt 3101) = some (b32 p.batch) ∧
    t.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstAt 3129) = some (w32 (headsW p)) ∧
    t.regs (dstAt 3116) = some (w32 c.tl) ∧
    (j.val ≥ 1 → t.regs (dstAt 3133) = some (w32 (ps1 (laneW L g) c.tl c.u1))) ∧
    (j.val ≥ 2 → t.regs (dstAt 3137) =
      some (w32 (psk (laneW L g) (ps1 (laneW L g) c.tl c.u1) c.u2 1))) ∧
    (j.val ≥ 3 → t.regs (dstAt 3141) =
      some (w32 (psk (laneW L g)
        (psk (laneW L g) (ps1 (laneW L g) c.tl c.u1) c.u2 1) c.u4 3))) ∧
    (j.val ≥ 4 → t.regs (dstAt 3145) =
      some (w32 (psk (laneW L g) (psk (laneW L g)
        (psk (laneW L g) (ps1 (laneW L g) c.tl c.u1) c.u2 1) c.u4 3) c.u8 7)))
  | .total .first =>
    t.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
    t.regs (dstAt 3101) = some (b32 p.batch) ∧
    t.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstAt 3129) = some (w32 (headsW p)) ∧
    t.regs (dstAt 3116) = some (w32 c.tl) ∧
    t.regs (dstAt 3149) = some (w32 (prefixD L g c))
  | .word .loop | .down .loop | .up .loop _ | .total .loop =>
    t.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
    t.regs (dstAt 3101) = some (b32 p.batch) ∧
    t.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstAt 3129) = some (w32 (headsW p)) ∧
    t.regs (dstAt 3155) = some (w32 (addi (ctaW L g) 1)) ∧
    t.regs (dstAt 3163) = some (w32 (reqOf L g c.grp)) ∧
    t.regs (dstAt 3157) = some (w32 c.acc) ∧
    t.regs (dstAt 3156) = some (w32 (min32 (addi c.grp 31) (batchOf p false))) ∧
    (match d.site with
     | .word .loop => t.regs (dstAt 3168) = some (addrS p.cuQBase (reqOf L g c.grp))
     | .down .loop =>
       t.regs (dstAt 3165) = some (w32 c.w) ∧
       t.regs (dstAt 3170) = some (.pred (scmpi .eq .b (laneW L g) 31))
     | .up .loop j =>
       t.regs (dstAt 3116) = some (w32 c.tl) ∧
       LanePredRegs L g 3187 t ∧
       (j.val ≥ 1 → t.regs (dstAt 3194) = some (w32 (ps1 (laneW L g) c.tl c.u1))) ∧
       (j.val ≥ 2 → t.regs (dstAt 3197) =
         some (w32 (psk (laneW L g) (ps1 (laneW L g) c.tl c.u1) c.u2 1))) ∧
       (j.val ≥ 3 → t.regs (dstAt 3200) =
         some (w32 (psk (laneW L g)
           (psk (laneW L g) (ps1 (laneW L g) c.tl c.u1) c.u2 1) c.u4 3))) ∧
       (j.val ≥ 4 → t.regs (dstAt 3203) =
         some (w32 (psk (laneW L g) (psk (laneW L g)
           (psk (laneW L g) (ps1 (laneW L g) c.tl c.u1) c.u2 1) c.u4 3) c.u8 7)))
     | .total .loop =>
       t.regs (dstAt 3116) = some (w32 c.tl) ∧
       t.regs (dstAt 3149) = some (w32 (prefixD L g c))
     | _ => True)
  | .vote false | .pre false | .tiles false =>
    let r161 := sub32 c.cur (mul32 c.tot (headsW p))
    t.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
    t.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstAt 3129) = some (w32 (headsW p)) ∧
    t.regs (dstAt 3156) = some (w32 c.gx) ∧
    t.regs (dstAt 3116) = some (w32 c.tl) ∧
    t.regs (dstAt 3149) = some (w32 (prefixD L g c)) ∧
    t.regs (dstAt 3217) = some (w32 r161) ∧
    (match d.site with
     | .vote false =>
       t.regs (dstAt 3219) =
         some (.pred (scmp .le .s (mad32 (prefixD L g c) (headsW p) r161) (ctaW L g)))
     | .pre false =>
       t.regs (dstAt 3221) = some (w32 (popc c.bal)) ∧
       t.regs (dstAt 3226) = some (w32 (addi (popc c.bal) (-1))) ∧
       t.regs (dstAt 3101) = some (w32 (chosen c))
     | .tiles false =>
       t.regs (dstAt 3221) = some (w32 (popc c.bal)) ∧
       t.regs (dstAt 3101) = some (w32 (chosen c)) ∧
       t.regs (dstAt 3224) = some (w32 c.pv) ∧
       t.regs (dstAt 3230) = some (w32 (paramW p.batch)) ∧
       t.regs (dstAt 3229) = some (w32 (paramW 800))
     | _ => True)
  | .q0 | .q1 | .uk =>
    t.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
    t.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
    StageRegs L g t ∧
    t.regs (dstAt 3272) = some (w32 (rowOff p L g c)) ∧
    t.regs (dstAt 3367) = some (wideS (chosen c)) ∧
    t.regs (dstAt 3368) = some (addrS p.cuQBase (chosen c)) ∧
    (d.site ≠ .q0 → t.regs (dstAt 3369) = some (w32 c.c0)) ∧
    (d.site = .uk →
      t.regs (dstAt 3371) = some (w32 (sub32 c.c0 c.c1)) ∧
      t.regs (dstAt 3372) = some (addrS p.usedKBase (chosen c)))
  | .wq | .ws .first | .sld .first _ | .wb false | .bld false _ | .fence false
  | .bsync false | .barr false =>
    t.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
    t.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
    StageRegs L g t ∧
    TileRegs p L g v d.site.pc t
  | .narr .first | .pst .first _ | .pwst .first _ | .parr .first | .pws .first
  | .pel .first | .parr2 .first | .pwend .first =>
    t.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
    t.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
    StageRegs L g t ∧
    TileRegs p L g v d.site.pc t ∧
    P1Regs p L g d.site.pc t
  | .ws .bias | .sld .bias _ | .wb true | .bld true _ | .fence true | .bsync true
  | .barr true | .stat false | .narr .bias | .pst .bias _ | .pwst .bias _ | .parr .bias
  | .pws .bias | .pel .bias | .parr2 .bias | .pwend .bias =>
    t.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
    t.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstAt 3282) = some (w32 (nbW L g)) ∧
    t.regs (dstAt 3398) = some (w32 (r166 p L g v)) ∧
    t.regs (dstAt 3423) = some (w32 (r169 p L g v)) ∧
    BiasRegs p L g v d.site.pc t
  | .ws .plain | .sld .plain _ | .sldw _ | .stat true | .narr .plain | .pst .plain _
  | .pwst .plain _ | .parr .plain | .pws .plain | .pel .plain | .parr2 .plain
  | .pwend .plain =>
    t.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
    t.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstAt 3282) = some (w32 (nbW L g)) ∧
    PlainRegs p L g v d.site.pc t
  | .fin _ | .finarr =>
    t.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
    t.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstAt 3282) = some (w32 (nbW L g)) ∧
    t.regs (dstAt 7606) = some (.pred (scmp .gt .s (laneW L g) (paramW p.batch))) ∧
    t.regs (dstAt 7613) = some (w32 (statA L g)) ∧
    t.regs (dstAt 7605) = some (w32 (paramW p.batch)) ∧
    t.regs (dstAt 5022) = some (w32 v.ppar)
  | .word .second | .down .second | .up .second _ | .total .second =>
    t.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
    t.regs (dstAt 3117) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstAt 7605) = some (w32 (paramW p.batch)) ∧
    t.regs (dstAt 5022) = some (w32 v.ppar) ∧
    (match d.site with
     | .word .second => t.regs (dstAt 7620) = some (addrU p.cuQBase (laneW L g))
     | .down .second => t.regs (dstAt 7617) = some (w32 c.w)
     | .up .second j =>
       t.regs (dstAt 7636) = some (w32 (headsW p)) ∧
       t.regs (dstAt 7624) = some (w32 c.tl) ∧
       LanePredRegs L g 7637 t ∧
       (j.val ≥ 1 → t.regs (dstAt 7644) = some (w32 (ps1 (laneW L g) c.tl c.u1))) ∧
       (j.val ≥ 2 → t.regs (dstAt 7647) =
         some (w32 (psk (laneW L g) (ps1 (laneW L g) c.tl c.u1) c.u2 1))) ∧
       (j.val ≥ 3 → t.regs (dstAt 7650) =
         some (w32 (psk (laneW L g)
           (psk (laneW L g) (ps1 (laneW L g) c.tl c.u1) c.u2 1) c.u4 3))) ∧
       (j.val ≥ 4 → t.regs (dstAt 7653) =
         some (w32 (psk (laneW L g) (psk (laneW L g)
           (psk (laneW L g) (ps1 (laneW L g) c.tl c.u1) c.u2 1) c.u4 3) c.u8 7)))
     | .total .second =>
       t.regs (dstAt 7636) = some (w32 (headsW p)) ∧
       t.regs (dstAt 7624) = some (w32 c.tl) ∧
       t.regs (dstAt 7656) = some (w32 (prefixD L g c))
     | _ => True)
  | .word .loop2 | .down .loop2 | .up .loop2 _ | .total .loop2 =>
    t.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
    t.regs (dstAt 7636) = some (w32 (headsW p)) ∧
    t.regs (dstAt 7605) = some (w32 (paramW p.batch)) ∧
    t.regs (dstAt 5022) = some (w32 v.ppar) ∧
    t.regs (dstAt 7659) = some (w32 (ctaOf L g true)) ∧
    t.regs (dstAt 7663) = some (w32 (addi (ctaOf L g true) 1)) ∧
    t.regs (dstAt 7671) = some (w32 (reqOf L g c.grp)) ∧
    t.regs (dstAt 7665) = some (w32 c.acc) ∧
    t.regs (dstAt 7661) = some (w32 (min32 (addi c.grp 31) (batchOf p true))) ∧
    (match d.site with
     | .word .loop2 => t.regs (dstAt 7676) = some (addrS p.cuQBase (reqOf L g c.grp))
     | .down .loop2 =>
       t.regs (dstAt 7673) = some (w32 c.w) ∧
       t.regs (dstAt 7678) = some (.pred (scmpi .eq .b (laneW L g) 31))
     | .up .loop2 j =>
       t.regs (dstAt 7624) = some (w32 c.tl) ∧
       LanePredRegs L g 7695 t ∧
       (j.val ≥ 1 → t.regs (dstAt 7702) = some (w32 (ps1 (laneW L g) c.tl c.u1))) ∧
       (j.val ≥ 2 → t.regs (dstAt 7705) =
         some (w32 (psk (laneW L g) (ps1 (laneW L g) c.tl c.u1) c.u2 1))) ∧
       (j.val ≥ 3 → t.regs (dstAt 7708) =
         some (w32 (psk (laneW L g)
           (psk (laneW L g) (ps1 (laneW L g) c.tl c.u1) c.u2 1) c.u4 3))) ∧
       (j.val ≥ 4 → t.regs (dstAt 7711) =
         some (w32 (psk (laneW L g) (psk (laneW L g)
           (psk (laneW L g) (ps1 (laneW L g) c.tl c.u1) c.u2 1) c.u4 3) c.u8 7)))
     | .total .loop2 =>
       t.regs (dstAt 7624) = some (w32 c.tl) ∧
       t.regs (dstAt 7656) = some (w32 (prefixD L g c))
     | _ => True)
  | .vote true | .pre true | .tiles true =>
    t.regs (dstAt 3104) = some (w32 (laneW L g)) ∧
    t.regs (dstAt 7636) = some (w32 (headsW p)) ∧
    t.regs (dstAt 5022) = some (w32 v.ppar) ∧
    t.regs (dstAt 7624) = some (w32 c.tl) ∧
    t.regs (dstAt 7656) = some (w32 (prefixD L g c)) ∧
    (match d.site with
     | .vote true =>
       t.regs (dstAt 7725) = some (.pred (scmp .le .s
         (mad32 (prefixD L g c) (headsW p) (sub32 c.cur (mul32 c.tot (headsW p))))
         (ctaOf L g true)))
     | .pre true =>
       t.regs (dstAt 7727) = some (w32 (popc c.bal)) ∧
       t.regs (dstAt 7730) = some (w32 (addi (popc c.bal) (-1)))
     | .tiles true =>
       t.regs (dstAt 7727) = some (w32 (popc c.bal))
     | _ => True)
  | .wend _ | .barEnd _ | .exit _ =>
    t.regs (dstAt 5022) = some (w32 v.ppar) ∧
    t.regs (dstAt 7737) = some (sbSi L g 192)

/-- Concrete state predicate of the control site machine. -/
@[expose] def AtD (p : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  t.pc = d.site.pc ∧ t.fault = none ∧ t.sub = d.k.val ∧ t.acc = d.acc ∧
  StartRegs p L g t ∧ SiteRegs p L g d t

/-- The softmax control machine as a Pure-PCC v5.3 `SiteMachine .deferred`. -/
@[expose, reducible]
def code (p : Params) (L : Launch) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g where
  D := D
  init := D.mk' .setmax {}
  pc := (·.site.pc)
  sub := (·.k.val)
  acc := (·.acc)
  AtD := AtD p L g
  atD_pc h := h.1
  atD_fault h := h.2.1
  guardOk _ gd := gd = none
  guardOk_sound _ h := by subst h; rfl
  inv := Inv
  next := succ p L g

/-- The control machine carrying the warp bound `g % L.block / 32 < 8` established at dispatch. -/
@[expose, reducible]
def warpCode (p : Params) (L : Launch) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g :=
  { code p L g with inv := fun d => Inv d ∧ g % L.block / 32 < 8 }

end Control

/-! ### Data-plane state, transitions, and `SiteMachine .deferred` -/

/-- Full data-plane values recorded by the softmax machine. -/
structure V where
  sc : ScanD := {}
  ukw : BitVec 64 := 0
  nb : BitVec 64 := 0
  bt : BitVec 64 := 0
  bpar : BitVec 64 := 0
  spar : BitVec 64 := 0
  ppar : BitVec 64 := 0
  pl : BitVec 64 := 0
  sv : Fin 4 → Nat → ℝ := fun _ _ => 0
  bk : Fin 16 → Nat → Bool := fun _ _ => false
  br : Fin 16 → Nat → ℝ := fun _ _ => 0
  /-- The reference maximum register `%r6196` at a round's start (also `%r6191`, `%r6195`). -/
  m : Value := .bits 32 0
  /-- The row-sum register `%r6197` at a round's start. -/
  l : Value := .bits 32 0

/-- Score element `n` (0 to 127) of the current round. -/
@[expose] def V.score (v : V) (n : Nat) : ℝ :=
  v.sv ⟨n / 32 % 4, Nat.mod_lt _ (by decide)⟩ (n % 32)

/-- Erase data fields to control fields. -/
@[expose] def V.ctl (v : V) : Control.V :=
  ⟨v.sc, v.ukw, v.nb, v.bt, v.bpar, v.spar, v.ppar, v.pl⟩

/-- Embed control fields into data fields. -/
@[expose] def Control.V.scheduler (v : Control.V) : Softmax.V :=
  { sc := v.sc, ukw := v.ukw, nb := v.nb, bt := v.bt,
    bpar := v.bpar, spar := v.spar, ppar := v.ppar, pl := v.pl }

/-- Full data-plane abstract state. -/
structure D where
  site : Site
  v : V
  k : Fin 4 := 0
  acc : List Value := []

abbrev D.mk' (s : Site) (v : V) : D := ⟨s, v, 0, []⟩
abbrev D.ite (c : Bool) (a b : D) : D := if c = true then a else b

/-- Erase a data state to its control state. -/
@[expose] def erase (d : D) : Control.D := ⟨d.site, d.v.ctl, d.k, d.acc⟩

/-- Embed a control state into a data state. -/
@[expose] def Control.D.scheduler (d : Control.D) : Softmax.D :=
  ⟨d.site, d.v.scheduler, d.k, d.acc⟩

theorem erase_scheduler (d : Control.D) : erase d.scheduler = d := rfl

/-! ### Data-plane round summaries -/

abbrev bpf (v : V) (n : Nat) : Bool := v.bk ⟨n / 8 % 16, Nat.mod_lt _ (by decide)⟩ (n % 8)

abbrev bps (p : Params) (v : V) (n : Nat) : ℝ :=
  v.br ⟨n / 8 % 16, Nat.mod_lt _ (by decide)⟩ (n % 8) * (s14 p : ℝ) + v.score n

@[expose] def mcnt (p : Params) (L : Launch) (g : Nat) (v : V) : BitVec 64 :=
  let r2169 := sub32 v.ukw (shl (maxi (Control.r169 p L g v.ctl) 0) 7)
  min32 (addi (add32 (add32 (or32 (andi (tidW L g) 127) (Control.r1808 p L g v.ctl))
    (sub32 v.sc.c0 v.sc.c1)) r2169) 1) r2169

@[expose] def foldF (p : Params) (L : Launch) (g : Nat) (v : V) : EReal :=
  foldM (mcnt p L g v) (bpe (bpf v) (bps p v))

abbrev bpeB (p : Params) (v : V) : Nat → EReal := bpe (bpf v) (bps p v)
@[expose] def recordBias (v : V) (c : Fin 16) (ws : List Value) : V :=
  { v with
    bk := Function.update v.bk c fun i => (halfOf ws i).isSome
    br := Function.update v.br c fun i => (halfOf ws i).getD 0 }

namespace Data

@[expose] def word32 (v : Value) (f : BitVec 64 → D) : Option (Option D) :=
  match v with
  | .bits 32 x => some (some (f x))
  | _ => some none

abbrev scAt (d : D) (s : Site) (f : ScanD → ScanD) : D :=
  D.mk' s { d.v with sc := f d.v.sc }

@[expose] def liftCtl (d : D) (c : Control.D) : D :=
  ⟨c.site, { d.v with
    sc := c.v.sc, ukw := c.v.ukw, nb := c.v.nb, bt := c.v.bt,
    bpar := c.v.bpar, spar := c.v.spar, ppar := c.v.ppar, pl := c.v.pl }, c.k, c.acc⟩

theorem erase_liftCtl (d : D) (c : Control.D) : erase (liftCtl d c) = c := rfl

/-! ### The data tables of the rounds

Each stretch of a round that computes data registers is a chain of `SoftOps` pieces
(`Ref/SoftPieces.lean`); the values the lane's registers hold at a site are the chain's values
from the round's inputs (`inF`, `inB`, `inP`: the score pairs and Bias halves the lane loaded, the
running maximum and sum, the scale words and the control words the stretch reads). -/

open SoftOps

/-- Score pair `j < 64` of the round's loads: elements `2 j`, `2 j + 1`. -/
@[expose] def pairV (v : V) (j : Nat) : Value :=
  .pair (.float .f32 (v.sv ⟨j / 16 % 4, Nat.mod_lt _ (by decide)⟩ (2 * (j % 16))))
    (.float .f32 (v.sv ⟨j / 16 % 4, Nat.mod_lt _ (by decide)⟩ (2 * (j % 16) + 1)))

/-- Bias half `h` of the round's Bias load `c`. -/
@[expose] def halfV (v : V) (c h : Nat) : Value :=
  hv16 (v.bk ⟨c % 16, Nat.mod_lt _ (by decide)⟩ h) (v.br ⟨c % 16, Nat.mod_lt _ (by decide)⟩ h)

/-- The thread's `%tid.x`. -/
@[expose] def tidX (L : Launch) (g : Nat) : Nat := (L.tidOf g).get .x

/-- The first round's inputs (at pc 3593, after the scale words' loads). -/
@[expose] def inF (p : Params) (L : Launch) (g : Nat) (v : V) (r : Nat) : Value :=
  if 7303 ≤ r ∧ r < 7367 then pairV v (r - 7303)
  else if 786 ≤ r ∧ r < 914 then halfV v ((r - 786) / 8) (7 - (r - 786) % 8)
  else if r = 1062 then b32 (g % L.block / 32)
  else if r = 1223 then w32 (sub32 v.sc.c0 v.sc.c1)
  else if r = 1224 then w32 v.ukw
  else if r = 1229 then w32 (Control.r169 p L g v.ctl)
  else if r = 2868 then w32 (Control.r1808 p L g v.ctl)
  else if r = 7135 then w32 (paramW p.invScaleBits)
  else if r = 7132 then w32 (paramW p.scaleLog2Bits)
  else .bits 32 0

/-- The first round's values: after the maximum (`narr .first`), then after each P-part
stretch. -/
@[expose] def vFA (p : Params) (L : Launch) (g : Nat) (v : V) : Nat → Value :=
  chainV (inF p L g v) (pcsFA (tidX L g))
@[expose] def vF0 (p : Params) (L : Launch) (g : Nat) (v : V) : Nat → Value :=
  chainV (fun r => if r = 1230 then negS p else vFA p L g v r) pcsFB
@[expose] def vF1 (p : Params) (L : Launch) (g : Nat) (v : V) : Nat → Value :=
  chainV (vF0 p L g v) pcsFU1
@[expose] def vF2 (p : Params) (L : Launch) (g : Nat) (v : V) : Nat → Value :=
  chainV (vF1 p L g v) pcsFU2
@[expose] def vF3 (p : Params) (L : Launch) (g : Nat) (v : V) : Nat → Value :=
  chainV (vF2 p L g v) pcsFU3
@[expose] def vFE (p : Params) (L : Launch) (g : Nat) (v : V) : Nat → Value :=
  chainV (vF3 p L g v) pcsFE

/-- A Bias round's inputs (at pc 5279). -/
@[expose] def inB (p : Params) (L : Launch) (g : Nat) (v : V) (r : Nat) : Value :=
  if 7367 ≤ r ∧ r < 7431 then pairV v (r - 7367)
  else if 914 ≤ r ∧ r < 1042 then halfV v ((r - 914) / 8) (7 - (r - 914) % 8)
  else if r = 1062 then b32 (g % L.block / 32)
  else if r = 7132 then w32 (paramW p.scaleLog2Bits)
  else if r = 7896 then joinValue (w32 (paramW p.invScaleBits)) (w32 (paramW p.invScaleBits))
  else if r = 7251 then v.m
  else if r = 7257 then v.l
  else .bits 32 0

/-- The Bias round's exponent path (`%p632`, pc 5535): the software path when set. -/
@[expose] def bPath (p : Params) (L : Launch) (g : Nat) (v : V) : Bool :=
  scmp .lt .u v.bt (Control.r301 p L g v.ctl)

@[expose] def vBA (p : Params) (L : Launch) (g : Nat) (v : V) : Nat → Value :=
  chainV (inB p L g v) (pcsBA (tidX L g))
/-- The exponent stretch's inputs: the maximum's values, the negated scale and `%p632`. -/
@[expose] def inBB (p : Params) (L : Launch) (g : Nat) (v : V) (r : Nat) : Value :=
  if r = 1230 then negS p else if r = 634 then .pred (bPath p L g v) else vBA p L g v r
@[expose] def vB0 (p : Params) (L : Launch) (g : Nat) (v : V) : Nat → Value :=
  if bPath p L g v then chainV (inBB p L g v)
    (pcsBB ++ [.br 634 false 5977 true] ++ pcsBpB ++ pcsBC (tidX L g))
  else chainV (inBB p L g v)
    (pcsBB ++ [.br 634 false 5977 false] ++ pcsBpA ++ [.jump 6299] ++ pcsBC (tidX L g))
@[expose] def vB1 (p : Params) (L : Launch) (g : Nat) (v : V) : Nat → Value :=
  chainV (vB0 p L g v) pcsBU1
@[expose] def vB2 (p : Params) (L : Launch) (g : Nat) (v : V) : Nat → Value :=
  chainV (vB1 p L g v) pcsBU2
@[expose] def vB3 (p : Params) (L : Launch) (g : Nat) (v : V) : Nat → Value :=
  chainV (vB2 p L g v) pcsBU3
@[expose] def vBE (p : Params) (L : Launch) (g : Nat) (v : V) : Nat → Value :=
  chainV (vB3 p L g v) pcsBE

/-- The registers of the plain round's score pairs of loads `0 … 2` (`rScorePair .plain`). -/
@[expose] def plainPairs : List Nat :=
  [8690, 8689, 8688, 8687] ++ (List.range 44).map (7431 + ·)

/-- A plain round's inputs (at pc 6731, after the fourth load's wait). -/
@[expose] def inP (p : Params) (L : Launch) (g : Nat) (v : V) (r : Nat) : Value :=
  if r ∈ plainPairs then pairV v (plainPairs.idxOf r)
  else if 5284 ≤ r ∧ r < 5316 then .float .f32 (v.sv 3 (r - 5284))
  else if r = 5177 then w32 (tidW L g)
  else if r = 7133 then w32 (paramW p.scaleLog2Bits)
  else if r = 7255 then v.m
  else if r = 7257 then v.l
  else .bits 32 0

@[expose] def vPA (p : Params) (L : Launch) (g : Nat) (v : V) : Nat → Value :=
  chainV (inP p L g v) pcsPA
@[expose] def vP0 (p : Params) (L : Launch) (g : Nat) (v : V) : Nat → Value :=
  chainV (fun r => if r = 1230 then negS p
    else if r = 8692 then
      joinValue (w32 (paramW p.scaleLog2Bits)) (w32 (paramW p.scaleLog2Bits))
    else vPA p L g v r) pcsPB
@[expose] def vP1 (p : Params) (L : Launch) (g : Nat) (v : V) : Nat → Value :=
  chainV (vP0 p L g v) pcsPU1
@[expose] def vP2 (p : Params) (L : Launch) (g : Nat) (v : V) : Nat → Value :=
  chainV (vP1 p L g v) pcsPU2
@[expose] def vP3 (p : Params) (L : Launch) (g : Nat) (v : V) : Nat → Value :=
  chainV (vP2 p L g v) pcsPU3
@[expose] def vPE (p : Params) (L : Launch) (g : Nat) (v : V) : Nat → Value :=
  chainV (vP3 p L g v) pcsPE

/-- The maximum (`%r6196`) and row sum (`%r6197`) a round ends with. -/
@[expose] def endM (p : Params) (L : Launch) (g : Nat) : Rd → V → Value
  | .first, v => vFA p L g v 7256
  | .bias, v => vBA p L g v 7256
  | .plain, v => vPA p L g v 7256
@[expose] def endL (p : Params) (L : Launch) (g : Nat) : Rd → V → Value
  | .first, v => vFE p L g v 7257
  | .bias, v => vBE p L g v 7257
  | .plain, v => vPE p L g v 7257

@[expose] def afterRound (p : Params) (L : Launch) (g : Nat) (d : D) (r : Rd) : D :=
  let c := Control.afterRound p L g (erase d) r
  let d' := liftCtl d c
  { d' with v := { d'.v with m := endM p L g r d.v, l := endL p L g r d.v } }

/-- **The data registers tracked at a site** (besides the score pairs, Bias halves and negated
scale of `DataAt`). -/
@[expose] def trk : Site → List Nat
  | .ws .bias | .sld .bias _ | .wb true | .bld true _ | .fence true | .bsync true
  | .barr true => [7251, 7256, 7257]
  | .ws .plain | .sld .plain _ | .sldw _ => [7255, 7256, 7257]
  | .fin _ | .finarr => [7256, 7257]
  | .narr .first => trkNF
  | .pst .first 0 => trkPF ++ stF0
  | .pst .first 1 => trkPF ++ stF1
  | .pst .first 2 => trkPF ++ stF2
  | .pst .first 3 => trkPF ++ stF3
  | .pwst .first _ | .parr .first | .pws .first | .pel .first | .parr2 .first
  | .pwend .first => trkPF
  | .stat false | .narr .bias => trkSB
  | .pst .bias 0 => trkPB ++ stB0
  | .pst .bias 1 => trkPB ++ stB1
  | .pst .bias 2 => trkPB ++ stB2
  | .pst .bias 3 => trkPB ++ stB3
  | .pwst .bias _ | .parr .bias | .pws .bias | .pel .bias | .parr2 .bias
  | .pwend .bias => trkPB
  | .stat true | .narr .plain => trkSP
  | .pst .plain 0 => trkPP ++ stP0
  | .pst .plain 1 => trkPP ++ stP1
  | .pst .plain 2 => trkPP ++ stP2
  | .pst .plain 3 => trkPP ++ stP3
  | .pwst .plain _ | .parr .plain | .pws .plain | .pel .plain | .parr2 .plain
  | .pwend .plain => trkPP
  | _ => []

/-- **The values of the tracked registers** at a site. -/
@[expose] def tbl (p : Params) (L : Launch) (g : Nat) : Site → V → Nat → Value
  | .ws .bias, v, r | .sld .bias _, v, r | .wb true, v, r | .bld true _, v, r
  | .fence true, v, r | .bsync true, v, r | .barr true, v, r | .ws .plain, v, r
  | .sld .plain _, v, r | .sldw _, v, r | .fin _, v, r | .finarr, v, r =>
    if r = 7257 then v.l else v.m
  | .narr .first, v, r => vFA p L g v r
  | .pst .first 0, v, r => vF0 p L g v r
  | .pst .first 1, v, r => vF1 p L g v r
  | .pst .first 2, v, r | .pwst .first 0, v, r | .parr .first, v, r => vF2 p L g v r
  | .pst .first 3, v, r | .pwst .first 1, v, r | .pws .first, v, r | .pel .first, v, r
  | .parr2 .first, v, r | .pwend .first, v, r => vF3 p L g v r
  | .stat false, v, r | .narr .bias, v, r => vBA p L g v r
  | .pst .bias 0, v, r => vB0 p L g v r
  | .pst .bias 1, v, r => vB1 p L g v r
  | .pst .bias 2, v, r | .pwst .bias 0, v, r | .parr .bias, v, r => vB2 p L g v r
  | .pst .bias 3, v, r | .pwst .bias 1, v, r | .pws .bias, v, r | .pel .bias, v, r
  | .parr2 .bias, v, r | .pwend .bias, v, r => vB3 p L g v r
  | .stat true, v, r | .narr .plain, v, r => vPA p L g v r
  | .pst .plain 0, v, r => vP0 p L g v r
  | .pst .plain 1, v, r => vP1 p L g v r
  | .pst .plain 2, v, r | .pwst .plain 0, v, r | .parr .plain, v, r => vP2 p L g v r
  | .pst .plain 3, v, r | .pwst .plain 1, v, r | .pws .plain, v, r | .pel .plain, v, r
  | .parr2 .plain, v, r | .pwend .plain, v, r => vP3 p L g v r
  | _, _, _ => .bits 32 0

@[expose] def dataTag : Site → Option (Sum (Rd × Fin 4) (Sum (Bool × Fin 16) Rd))
  | .sld r c => some (.inl (r, c))
  | .bld b c => some (.inr (.inl (b, c)))
  | .pwend r => some (.inr (.inr r))
  | _ => none

private theorem dataTag_eq_sld {s : Site} {r : Rd} {c : Fin 4}
    (h : dataTag s = some (.inl (r, c))) : s = .sld r c := by
  cases s <;> simp [dataTag] at h; rw [h.1, h.2]

private theorem dataTag_eq_bld {s : Site} {b : Bool} {c : Fin 16}
    (h : dataTag s = some (.inr (.inl (b, c)))) : s = .bld b c := by
  cases s <;> simp [dataTag] at h; rw [h.1, h.2]

private theorem dataTag_eq_pwend {s : Site} {r : Rd}
    (h : dataTag s = some (.inr (.inr r))) : s = .pwend r := by
  cases s <;> simp [dataTag] at h; rw [h]

/-- Data-plane successor transition function. -/
@[expose] def succ (p : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match dataTag d.site with
  | some (.inl (r, c)) =>
    match e.kind with
    | .tc (.ld _ vals _) =>
      match flAll vals with
      | some xs =>
        let v := { d.v with sv := Function.update d.v.sv c xs }
        match r with
        | .plain => some (some ⟨.sldw c, v, 1, []⟩)
        | r => some (some (D.mk' (if c.val = 3 then afterLoads r else .sld r (c + 1)) v))
      | none => some none
    | _ => none
  | some (.inr (.inl (b, c))) =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok x =>
        if biasOk x = true then
          if d.k.val < 3 then some (some { d with k := d.k + 1, acc := d.acc ++ [x] })
          else some (some (D.mk' (if c.val = 15 then .fence b else .bld b (c + 1))
            (recordBias d.v c (d.acc ++ [x]))))
        else some none
      | .error _ => none
    | _ => none
  | some (.inr (.inr r)) =>
    match e.kind with
    | .wait _ _ ok _ _ => some (some (if ok then afterRound p L g d r else d))
    | _ => none
  | none => (Control.succ p L g (erase d) e).map (Option.map (liftCtl d))

/-! ### Semantic data-register predicates (`DataAt`) -/

/-- Packed score-pair register `j : Fin 16` of load chunk `c : Fin 4` in round `r`. -/
@[expose] def rScorePair (r : Rd) (c : Fin 4) (j : Fin 16) : Nat :=
  dstAt ((Site.sld r c).pc + 16 - j.val)

/-- Loaded score register `i : Fin 32` of plain load chunk `c : Fin 4`. -/
@[expose] def rLoaded (c : Fin 4) (i : Fin 32) : Nat :=
  tcDstAt (Site.sld .plain c).pc i.val

/-- Unpacked bias half register `h : Fin 8` of bias load `(b, c)`. -/
@[expose] def rBiasHalf (b : Bool) (c : Fin 16) (h : Fin 8) : Nat :=
  if h.val % 2 = 0 then dstAt ((Site.bld b c).pc + 4 - h.val / 2)
  else dst1At ((Site.bld b c).pc + 4 - h.val / 2)

/-- Negated exponent scale register (`%r170`, written by `neg.f32` at pc 4398). -/
@[expose] def rNegScale : Nat := dstAt 4398

/-- Score pairs packed from chunks `0 .. n - 1` of round `r`. -/
@[expose] def ScorePairsPrefix (r : Rd) (v : V) (n : Nat) (t : TState) : Prop :=
  ∀ (c : Fin 4), c.val < n → ∀ (j : Fin 16),
    t.regs (rScorePair r c j) =
      some (.pair (.float .f32 (v.sv c (2 * j.val))) (.float .f32 (v.sv c (2 * j.val + 1))))

/-- Raw 32 `f32` registers loaded by plain chunk `c` before packing. -/
@[expose] def LoadedChunk (v : V) (c : Fin 4) (t : TState) : Prop :=
  ∀ (i : Fin 32), t.regs (rLoaded c i) = some (.float .f32 (v.sv c i.val))

/-- Bias halves unpacked from bias loads `0 .. n - 1` of round `b`. -/
@[expose] def BiasHalvesPrefix (b : Bool) (v : V) (n : Nat) (t : TState) : Prop :=
  ∀ (c : Fin 16), c.val < n → ∀ (h : Fin 8),
    t.regs (rBiasHalf b c h) = some (hv16 (v.bk c h.val) (v.br c h.val))

/-- The incremental data predicate of the score pairs, Bias halves and negated scale. -/
@[expose] def DataAt0 (p : Params) (d : D) (t : TState) : Prop :=
  let v := d.v
  match d.site with
  | .sld r c =>
    ScorePairsPrefix r v c.val t ∧
    (r ≠ .first → t.regs rNegScale = some (negS p))
  | .sldw c =>
    LoadedChunk v c t ∧ ScorePairsPrefix .plain v c.val t ∧
    t.regs rNegScale = some (negS p)
  | .wb b =>
    ScorePairsPrefix (rdOf b) v 4 t ∧
    (b = true → t.regs rNegScale = some (negS p))
  | .bld b c =>
    d.acc.all biasOk = true ∧
    ScorePairsPrefix (rdOf b) v 4 t ∧
    BiasHalvesPrefix b v c.val t ∧
    (b = true → t.regs rNegScale = some (negS p))
  | .fence b | .bsync b | .barr b =>
    ScorePairsPrefix (rdOf b) v 4 t ∧
    BiasHalvesPrefix b v 16 t ∧
    (b = true → t.regs rNegScale = some (negS p))
  | .ws .bias | .ws .plain | .stat _ | .narr .bias | .narr .plain
  | .pst _ _ | .pwst _ _ | .parr _ | .pws _ | .pel _ | .parr2 _ | .pwend _ =>
    t.regs rNegScale = some (negS p)
  | _ => True

/-- **The data predicate**: `DataAt0` and the tracked registers' values (`trk`, `tbl`). -/
@[expose] def DataAt (p : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  DataAt0 p d t ∧ ∀ r ∈ trk d.site, t.regs r = some (tbl p L g d.site d.v r)

/-- Concrete state predicate of the data site machine. -/
@[expose] def AtD (p : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  Control.AtD p L g (erase d) t ∧ DataAt p L g d t

/-- The softmax data machine as a Pure-PCC v5.3 `SiteMachine .deferred`. -/
@[expose, reducible]
def code (p : Params) (L : Launch) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g where
  D := D
  init := D.mk' .setmax {}
  pc := (·.site.pc)
  sub := (·.k.val)
  acc := (·.acc)
  AtD := AtD p L g
  atD_pc h := h.1.1
  atD_fault h := h.1.2.1
  guardOk _ gd := gd = none
  guardOk_sound _ h := by subst h; rfl
  inv d := Control.Inv (erase d)
  next := succ p L g

/-- The data machine carrying the warp bound `g % L.block / 32 < 8`. -/
@[expose, reducible]
def warpCode (p : Params) (L : Launch) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g :=
  { code p L g with inv := fun d => Control.Inv (erase d) ∧ g % L.block / 32 < 8 }

private theorem erase_afterRound (p : Params) (L : Launch) (g : Nat) (d : D) (r : Rd) :
    erase (afterRound p L g d r) = Control.afterRound p L g (erase d) r := by
  unfold afterRound
  generalize Control.afterRound p L g (erase d) r = c
  cases c with | mk s v k acc => cases v; cases r <;> rfl

/-- `Data.code` lies `SiteMachine.Over` `Control.code` via `erase` and `DataAt`. -/
theorem over (p : Params) (L : Launch) (g : Nat) :
    SiteMachine.Over (code p L g) (Control.code p L g) erase (DataAt p L g) where
  pc _ := rfl
  inv _ := Iff.rfl
  atD _ _ := Iff.rfl
  guard _ _ h := h
  next {d e d'} hn := by
    change succ p L g d e = some (some d') at hn
    unfold succ at hn
    cases ht : dataTag d.site with
    | none =>
      simp only [ht] at hn
      cases hcs : Control.succ p L g (erase d) e with
      | none => simp [hcs] at hn
      | some o =>
        cases o with
        | none => simp [hcs] at hn
        | some c =>
          simp only [hcs, Option.map_some, Option.some.injEq] at hn
          subst hn; exact hcs
    | some tag =>
      rcases tag with ⟨r, c⟩ | ⟨b, c⟩ | r
      · have hs := dataTag_eq_sld ht
        cases d with | mk site v k acc =>
        simp only at hs; subst hs; simp only [ht] at hn
        cases he : e.kind with
        | tc tk =>
          cases tk with
          | ld a vals sh =>
            simp only [he] at hn
            cases hfl : flAll vals with
            | none => simp [hfl] at hn
            | some xs =>
              simp only [hfl] at hn
              cases r <;> simp only [Option.some.injEq] at hn <;> subst hn <;>
                (dsimp only [Control.code, erase, V.ctl]; simp only [Control.succ, he])
          | _ => simp [he] at hn
        | _ => simp [he] at hn
      · have hs := dataTag_eq_bld ht
        cases d with | mk site v k acc =>
        simp only at hs; subst hs; simp only [ht] at hn
        cases he : e.kind with
        | rd a bs =>
          simp only [he] at hn
          cases hr : rebuild 3 bs with
          | error f => simp [hr] at hn
          | ok x =>
            simp only [hr] at hn
            split at hn
            · split at hn
              · simp only [Option.some.injEq] at hn; subst hn
                exact show Control.succ p L g ⟨.bld b c, v.ctl, k, acc⟩ e = _ by
                  simp only [Control.succ, *]; rfl
              · simp only [Option.some.injEq] at hn; subst hn
                exact show Control.succ p L g ⟨.bld b c, v.ctl, k, acc⟩ e = _ by
                  simp only [Control.succ, *]; rfl
            · cases hn
        | _ => simp [he] at hn
      · have hs := dataTag_eq_pwend ht
        cases d with | mk site v k acc =>
        simp only at hs; subst hs; simp only [ht] at hn
        cases he : e.kind with
        | wait l par ok acq sc =>
          simp only [he, Option.some.injEq] at hn; subst hn
          change Control.succ p L g ⟨.pwend r, v.ctl, k, acc⟩ e = _
          simp only [Control.succ, he]
          cases ok
          · rfl
          · simp only [↓reduceIte, erase_afterRound]; rfl
        | _ => simp [he] at hn
  stop {d e} hn := by
    change succ p L g d e = none at hn
    unfold succ at hn
    cases ht : dataTag d.site with
    | none =>
      simp only [ht] at hn
      cases hcs : Control.succ p L g (erase d) e with
      | none => exact hcs
      | some o => simp [hcs] at hn
    | some tag =>
      rcases tag with ⟨r, c⟩ | ⟨b, c⟩ | r
      · have hs := dataTag_eq_sld ht
        cases d with | mk site v k acc =>
        simp only at hs; subst hs; simp only [ht] at hn
        cases he : e.kind with
        | tc tk =>
          cases tk with
          | ld a vals sh =>
            simp only [he] at hn
            cases hfl : flAll vals with
            | none => simp [hfl] at hn
            | some xs => cases r <;> simp [hfl] at hn
          | _ =>
            exact show Control.succ p L g ⟨.sld r c, v.ctl, k, acc⟩ e = none by
              simp only [Control.succ, he]
        | _ =>
          exact show Control.succ p L g ⟨.sld r c, v.ctl, k, acc⟩ e = none by
            simp only [Control.succ, he]
      · have hs := dataTag_eq_bld ht
        cases d with | mk site v k acc =>
        simp only at hs; subst hs; simp only [ht] at hn
        cases he : e.kind with
        | rd a bs =>
          simp only [he] at hn
          cases hr : rebuild 3 bs with
          | error f =>
            exact show Control.succ p L g ⟨.bld b c, v.ctl, k, acc⟩ e = none by
              simp only [Control.succ, he, hr]
          | ok x =>
            simp only [hr] at hn
            split at hn
            · split at hn <;> simp at hn
            · simp at hn
        | _ =>
          exact show Control.succ p L g ⟨.bld b c, v.ctl, k, acc⟩ e = none by
            simp only [Control.succ, he]
      · have hs := dataTag_eq_pwend ht
        cases d with | mk site v k acc =>
        simp only at hs; subst hs; simp only [ht] at hn
        cases he : e.kind with
        | wait _ _ _ _ _ => simp [he] at hn
        | _ =>
          exact show Control.succ p L g ⟨.pwend r, v.ctl, k, acc⟩ e = none by
            simp only [Control.succ, he]

/-- `Data.code` erases to `Control.code` via `erase`. -/
theorem erases (p : Params) (L : Launch) (g : Nat) :
    SiteMachine.Erases (code p L g) (Control.code p L g) erase :=
  (over p L g).erases rfl

end Data

/-! ### Event-shape table (`Ev`) and ghost ledger (`cls`, `MC`) -/

@[expose] def pollW (d : Control.D) : BitVec 64 :=
  match d.site with
  | .wq => i32 1
  | .ws .first | .wb false | .pwend .first => i32 0
  | .ws _ => d.v.spar
  | .wb true => d.v.bpar
  | _ => d.v.ppar

@[expose] def votePredS (p : Params) (L : Launch) (g : Nat) (l : Bool) (c : ScanD) : Bool :=
  scmp .le .s (mad32 (prefixD L g c) (headsW p) (sub32 c.cur (mul32 c.tot (headsW p))))
    (ctaOf L g l)

abbrev rdOrUb (e : Event) : Prop := (∃ a bs, e.kind = .rd a bs) ∨ ∃ f, e.kind = .ub f

abbrev tcLdOrUb (e : Event) : Prop :=
  (∃ a vals sh, e.kind = .tc (.ld a vals sh)) ∨ ∃ f, e.kind = .ub f

/-- The partial sum shuffled at `up k j`. -/
@[expose] def partialAt (L : Launch) (g : Nat) (c : ScanD) : Fin 5 → BitVec 64
  | 0 => c.tl
  | 1 => ps1 (laneW L g) c.tl c.u1
  | 2 => psk (laneW L g) (ps1 (laneW L g) c.tl c.u1) c.u2 1
  | 3 => psk (laneW L g) (psk (laneW L g) (ps1 (laneW L g) c.tl c.u1) c.u2 1) c.u4 3
  | 4 => psk (laneW L g) (psk (laneW L g)
      (psk (laneW L g) (ps1 (laneW L g) c.tl c.u1) c.u2 1) c.u4 3) c.u8 7

/-- The event-shape table of the softmax control machine. -/
@[expose] def Control.Ev (p : Params) (L : Launch) (g : Nat) (d : Control.D) (e : Event) : Prop :=
  match d.site with
  | .setmax => ∃ inc n inst, e.kind = .setMaxReg inc n inst
  | .bar1 => e.kind = .bar 2 (some 416) .sync
  | .barEnd _ => e.kind = .bar 2 (some 416) .arrive ∨ ∃ f, e.kind = .ub f
  | .bsync _ => e.kind = .bar (if stg L g then 12 else 11) (some 128) .sync
  | .narr _ | .finarr => e.kind = .bar (nbW L g).toNat (some 64) .arrive
  | .wq | .ws _ | .wb _ | .pwend _ | .wend _ =>
    ∃ ok, e.kind = .wait (bl L g (pollOff d.site)) ((truncBits 32 (pollW d)).toNat % 2)
      ok true .cta
  | .barr _ | .parr _ | .parr2 _ =>
    e.kind = .arrive (bl L g (arrOff d.site)) 0 1 true .cta
  | .word _ | .q0 | .q1 | .uk | .bld _ _ => rdOrUb e
  | .vote l => ∃ b, e.kind = .vote (2 ^ 32 - 1) (votePredS p L g l d.v.sc) b
  | .down _ => ∃ r ok, e.kind = .shfl .down (w32 d.v.sc.w) 1 31 r ok
  | .up _ j => ∃ r ok, e.kind = .shfl .up (w32 (partialAt L g d.v.sc j)) (2 ^ j.val) 0 r ok
  | .total _ => ∃ r ok, e.kind = .shfl .idx (w32 (prefixD L g d.v.sc)) 31 31 r ok
  | .pre _ =>
    ∃ r ok, e.kind = .shfl .idx (w32 (prefixD L g d.v.sc))
      (truncBits 32 (addi (popc d.v.sc.bal) (-1))).toNat 31 r ok
  | .tiles _ =>
    ∃ r ok, e.kind = .shfl .idx (w32 d.v.sc.tl) (truncBits 32 (popc d.v.sc.bal)).toNat 31 r ok
  | .sld _ _ => tcLdOrUb e
  | .sldw _ =>
    if d.k.val == 1 then e.kind = .tc .waitLd ∨ (∃ f, e.kind = .ub f) else tcLdOrUb e
  | .pst _ _ =>
    if d.site.delayed && d.k.val == 0 then e.kind = .tc .waitLd
    else (∃ a vals sh, e.kind = .tc (.st a vals sh)) ∨ ∃ f, e.kind = .ub f
  | .pwst _ _ => e.kind = .tc .waitSt ∨ ∃ f, e.kind = .ub f
  | .stat _ | .fin _ => (∃ a bs, e.kind = .wr a bs) ∨ ∃ f, e.kind = .ub f
  | .fence _ => ∃ k sc, e.kind = .fenceProxy k sc
  | .pws _ => (∃ inst, e.kind = .warpBar 4294967295 inst) ∨ ∃ f, e.kind = .ub f
  | .pel _ =>
    (∃ inst ld, e.pc = d.site.pc ∧ e.kind = .elect (2 ^ 32 - 1) inst ld) ∨
      ∃ f, e.kind = .ub f
  | .exit _ => e.kind = .exit

/-- The event-shape table of the softmax data machine. -/
abbrev Ev (p : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  Control.Ev p L g (erase d) e

/-- Event classes of lane `g` for the softmax ghost ledger. -/
@[expose] def cls (L : Launch) (g : Nat) : Cnt → Event → Bool
  | .arrive o, e => match e.kind with | .arrive m _ _ _ _ => decide (m = bl L g o) | _ => false
  | .acquire o, e => match e.kind with
    | .wait m _ true _ _ => decide (m = bl L g o) | _ => false
  | .bar2, e => match e.kind with | .bar i _ _ => decide (i = 2) | _ => false
  | .nb, e => match e.kind with | .bar i _ _ => decide (i = (nbW L g).toNat) | _ => false
  | .sb, e => match e.kind with
    | .bar i _ _ => decide (i = if stg L g then 12 else 11) | _ => false
  | .tcld, e => match e.kind with | .tc (.ld ..) => true | _ => false
  | .tcst, e => match e.kind with | .tc (.st ..) => true | _ => false
  | .sst, e => match e.kind with | .wr .. => true | _ => false
  | .shfl, e => match e.kind with | .shfl .. => true | _ => false
  | .vote, e => match e.kind with | .vote .. => true | _ => false
  | .won pc, e => match e.kind with
    | .elect _ _ ld => decide (e.pc = pc) && decide (ld = laneOf L g) | _ => false

/-- The counted softmax data machine. -/
abbrev MC (p : Params) (L : Launch) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g :=
  (Data.code p L g).counted (cls L g)

/-- The counted softmax control machine. -/
abbrev Control.MC (p : Params) (L : Launch) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g :=
  (Control.code p L g).counted (cls L g)

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax

/-! ## The data step with the control state (`Over.DataStepC`) -/

namespace PTX.V5.SiteMachine
open PTX PTX.V5.Core

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- **The data step with the control state's concrete state**: as `Over.DataStep`, but the
successor's data predicate is needed only at a stop state where the control machine's successor
holds (its `AtD`, in particular its `pc`). -/
@[expose] def Over.DataStepC (C' C : SiteMachine .deferred K A L g) (er : C'.D → C.D)
    (DataAt : C'.D → TState → Prop) (d : C'.D) : Prop :=
  ∀ {t e u d'} ins, C'.AtD d t → C'.inv d → K.code[C'.pc d]? = some ins →
    Fires (C'.pc d) (eventTmpl A L g t ins.op) e (some u) → C'.next d e = some (some d') →
    (∀ t', Relation.ReflTransGen (Tau K A L g) u t' → Stops K A L g t' → C.AtD (er d') t' →
      DataAt d' t') ∨ Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) u

/-- A `.deferred` value state obeys its obligations from the control machine's and a data step
that may use the control successor's concrete state. -/
theorem Over.stepAtC {C' C : SiteMachine .deferred K A L g} {er : C'.D → C.D}
    {DataAt : C'.D → TState → Prop} (hO : Over C' C er DataAt) (hS : ∀ c, C.StepAt c)
    {d : C'.D} (hD : Over.DataStepC C' C er DataAt d) : C'.StepAt d where
  site := by
    intro hi
    obtain ⟨ins, hc, hl, hg⟩ := (hS (er d)).site ((hO.inv d).mp hi)
    exact ⟨ins, by rw [hO.pc]; exact hc, hl, hO.guard d _ hg⟩
  step := by
    intro t e u ins ht hi hc0 hf0
    have htc : C.AtD (er d) t := ((hO.atD d t).mp ht).1
    have hic := (hO.inv d).mp hi
    have hc : K.code[C.pc (er d)]? = some ins := by rw [← hO.pc]; exact hc0
    have hf : Fires (C.pc (er d)) (eventTmpl A L g t ins.op) e (some u) := by
      rw [← hO.pc]; exact hf0
    rcases hn : C'.next d e with _ | _ | d'
    · rcases (hS (er d)).step ins htc hic hc hf with (hx | ⟨_, _, hx, -⟩) | ⟨-, hd⟩
      · rw [hO.stop hn] at hx; cases hx
      · rw [hO.stop hn] at hx; cases hx
      · exact .inr ⟨rfl, hd⟩
    · exact .inl (.inl rfl)
    · have hx := hO.next hn
      rcases (hS (er d)).step ins htc hic hc hf with (hy | ⟨c', t', hy, hl, hg⟩) | ⟨hy, -⟩
      · rw [hx] at hy; cases hy
      · rw [hx] at hy
        cases hy
        rcases hD ins ht hi hc0 hf0 hn with hF2 | ⟨s, f, hs, hub⟩
        · have hs1 : Stops K A L g t' := ⟨_, out_eq_steps hS hg⟩
          rcases hg with ⟨hga, hgi⟩ | hub
          · exact .inl (.inr ⟨d', t', rfl, hl,
              .inl ⟨(hO.atD d' t').mpr ⟨hga, hF2 t' hl hs1 hga⟩, (hO.inv d').mpr hgi⟩⟩)
          · exact .inl (.inr ⟨d', t', rfl, hl, .inr hub⟩)
        · exact .inl (.inr ⟨d', s, rfl, hs, .inr ⟨f, hub⟩⟩)
      · rw [hx] at hy; cases hy

/-- The plain data step gives the step with the control state. -/
theorem Over.DataStep.toC {C' C : SiteMachine .deferred K A L g} {er : C'.D → C.D}
    {DataAt : C'.D → TState → Prop} {d : C'.D} (h : Over.DataStep C' DataAt d) :
    Over.DataStepC C' C er DataAt d :=
  fun ins ht hi hc hf hn => (h ins ht hi hc hf hn).imp (fun h t' hr hs _ => h t' hr hs) id

end PTX.V5.SiteMachine


/-! # The split data step: `DataAt0` and the tracked registers

`DataStep` of the extended `DataAt` from a step of the old predicate (`DataAt0`, `Step0`) and a
step of the tracked registers (`TrkStep`, which may use the control successor's `AtD`). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data
open PTX PTX.V5 PTX.V5.Core

noncomputable section

/-- The old data predicate with the machine's parameters. -/
abbrev DataAt0' (p : Params) (_L : Launch) (_g : Nat) (d : D) (t : TState) : Prop :=
  DataAt0 p d t

/-- The tracked registers' values. -/
abbrev Trk (p : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  ∀ r ∈ trk d.site, t.regs r = some (tbl p L g d.site d.v r)

/-- The step of the old data predicate. -/
abbrev Step0 (p : Params) (L : Launch) (g : Nat) (d : D) : Prop :=
  SiteMachine.Over.DataStep (code p L g) (DataAt0' p L g) d

/-- **The step of the tracked registers**, at the stop states where the control successor holds. -/
@[expose] def TrkStep (p : Params) (L : Launch) (g : Nat) (d : D) : Prop :=
  ∀ {t e u d'} ins, (code p L g).AtD d t → (code p L g).inv d →
    kernel.code[(code p L g).pc d]? = some ins →
    Fires ((code p L g).pc d) (eventTmpl Assumptions.all L g t ins.op) e (some u) →
    (code p L g).next d e = some (some d') →
    (∀ t', Relation.ReflTransGen (Tau kernel Assumptions.all L g) u t' →
      Stops kernel Assumptions.all L g t' → Control.AtD p L g (erase d') t' →
      Trk p L g d' t') ∨ Core.Machine.Dead (K := kernel) (A := Assumptions.all) (L := L) (g := g) u

/-- **The data step of the extended predicate** from its two halves. -/
theorem dataStepC {p : Params} {L : Launch} {g : Nat} {d : D} (h0 : Step0 p L g d)
    (h1 : TrkStep p L g d) :
    SiteMachine.Over.DataStepC (code p L g) (Control.code p L g) erase (DataAt p L g) d := by
  unfold SiteMachine.Over.DataStepC
  intro t e u d' ins hat hi hc hf hn
  rcases h0 ins hat hi hc hf hn with h0 | hd
  · rcases h1 ins hat hi hc hf hn with h1 | hd
    · exact .inl fun t' hr hs hc' => ⟨h0 t' hr hs, h1 t' hr hs hc'⟩
    · exact .inr hd
  · exact .inr hd

/-- A tracked step to a site that tracks nothing. -/
theorem trkStep_nil {p : Params} {L : Launch} {g : Nat} {d : D}
    (h : ∀ e d', succ p L g d e = some (some d') → trk d'.site = []) : TrkStep p L g d :=
  fun _ _ _ _ _ hn => .inl fun _ _ _ _ r hr => by
    change succ p L g _ _ = _ at hn
    rw [h _ _ hn] at hr; cases hr

end
end PTX.Kernels.TmlFa4Fwd.Proof.Softmax.Data

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Assumptions
public import Kernels.TmlFa4Fwd.Proof.Contracts
public import Kernels.TmlFa4Fwd.Proof.Lib.Arith32
public import Lemmas.V5.Core.Values
public import Lemmas.V5.Machine

public section

/-! # Pure-PCC v5.3 correction site machines (`Ref/Correction.lean`)

Control and Data site machines for the four correction warps (warps 8..11, pcs 7746..9205),
using `PTX.V5.SiteMachine .deferred` with semantic register anchors extracted from `Decoded.kernel`
(zero `Lemmas/Flow` imports, zero `Cert` public imports, zero raw numeric register tuples, zero
`factsFrom`/`Ref.Live`). `Data.code` lies over `Control.code` via `SiteMachine.Over` and
`SiteMachine.Erases`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Correction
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
    | .float f => match f.dsts with | some r :: _ => r | _ => 0
    | .cvt c => c.d
    | .warp w => match w.dsts with | some r :: _ => r | _ => 0
    | .mem m => match m.dsts with | some r :: _ => r | _ => 0
    | _ => 0
  | none => 0

/-- Tensor-memory address register of a `tcgen05.ld` or `tcgen05.st` at `pc`. -/
@[expose] def tcAddrRegAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .tcLd _ ta _ _ => ta
    | .tcSt ta _ _ => ta
    | _ => 0
  | none => 0

/-- `i`-th destination register of a `tcgen05.ld` at `pc`. -/
@[expose] def tcDstRegAt (pc : Nat) (i : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .tcLd ds _ _ _ => ds.getD i 0
    | _ => 0
  | none => 0

/-- `i`-th source register of a `tcgen05.st` at `pc`. -/
@[expose] def tcSrcRegAt (pc : Nat) (i : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .tcSt _ ss _ => match ss.getD i (.imm 0) with | .reg r => r | _ => 0
    | _ => 0
  | none => 0

/-- Base address register of a memory instruction at `pc`. -/
@[expose] def memAddrRegAt (pc : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .mem m => match m.addr.base with | .reg r _ => r | _ => 0
    | _ => 0
  | none => 0

/-- `i`-th source register of a memory store instruction at `pc`. -/
@[expose] def memSrcRegAt (pc : Nat) (i : Nat) : Nat :=
  match Decoded.kernel.code[pc]? with
  | some ins =>
    match ins.op with
    | .mem m => match m.srcs.getD i (.imm 0) with | .reg r => r | _ => 0
    | _ => 0
  | none => 0

/-! ### Value abbreviations and Flow-free scheduler arithmetic -/

abbrev w32 (x : BitVec 64) : Value := .bits 32 x
abbrev fv (x : ℝ) : Value := .float .f32 x
abbrev fp (x y : ℝ) : Value := .pair (fv x) (fv y)
abbrev ori (x : BitVec 64) (n : Int) : BitVec 64 := r32 x ||| i32 n
abbrev sbW (L : Launch) : BitVec 64 := BitVec.ofNat 64 L.sharedBase
abbrev sbi (L : Launch) (n : Int) : Value := .bits 32 (addi (sbW L) n)
abbrev wideS (i : BitVec 64) : Value :=
  .bits 64 (truncBits (2 * 32) (BitVec.ofInt 64 (toSigned 32 (r32 i) * toSigned 32 (i32 4))))
abbrev addrU (base : Nat) (i : BitVec 64) : Value :=
  .bits 64 (truncBits 64 (truncBits 64 (BitVec.ofNat 64 base) +
    truncBits 64 (BitVec.ofNat 64 ((r32 i).toNat * (i32 4).toNat))))
abbrev addrS (base : Nat) (i : BitVec 64) : Value :=
  .bits 64 (truncBits 64 (truncBits 64 (BitVec.ofNat 64 base) +
    truncBits 64 (truncBits (2 * 32)
      (BitVec.ofInt 64 (toSigned 32 (r32 i) * toSigned 32 (i32 4))))))

/-- Shared-memory mbarrier location for thread `g` at offset `off`. -/
abbrev bl (L : Launch) (g off : Nat) : Loc := ⟨.shared, g / L.block, L.sharedBase + off⟩

/-- The lane index as `%laneid` reads it. -/
abbrev laneW (L : Launch) (g : Nat) : BitVec 64 := truncBits 32 (BitVec.ofNat 64 (laneOf L g))

/-- The CTA index as `%ctaid.x` reads it. -/
abbrev ctaW (L : Launch) (g : Nat) : BitVec 64 :=
  truncBits 32 (BitVec.ofNat 64 ((L.ctaidOf (g / L.block)).get .x))

/-- A 32-bit parameter word as `ld.param` reads it. -/
abbrev paramW (n : Nat) : BitVec 64 := truncBits 32 (BitVec.ofNat 64 n)

/-- The heads as `ld.param` reads them. -/
abbrev headsW (p : Params) : BitVec 64 := paramW p.heads

/-- The batch size as the scan of pass `late` reads it. -/
@[expose] def batchOf (p : Params) (late : Bool) : BitVec 64 :=
  if late then paramW p.batch else BitVec.ofNat 64 p.batch

/-- Whether scan `k` belongs to the second pass. -/
@[expose] def scanLate : Scan → Bool
  | .second | .loop2 => true
  | _ => false

/-- The loop scan of pass `late`. -/
@[expose] def loopOf (late : Bool) : Scan := if late then .loop2 else .loop

/-- The tiles of 256 rows that a request of `dn - w` rows needs (rounded up). -/
@[expose] def tilesOf (dn w : BitVec 64) : BitVec 64 :=
  let r := sub32 dn w
  let s := add32 r (shru (shrs r 31) 24)
  add32 (shrs s 8) (sel (scmpi .gt .s r (-1) && scmp .ne .b r (andi s (-256))) (i32 1) (i32 0))

/-- The blocks of 128 rows that `x` rows need (rounded up). -/
@[expose] def ceil128 (x : BitVec 64) : BitVec 64 :=
  let s := add32 x (shru (shrs x 31) 25)
  add32 (shrs s 7) (sel (scmpi .gt .s x (-1) && scmp .ne .b x (andi s (-128))) (i32 1) (i32 0))

/-- Partial sums of the five `up` steps. -/
abbrev ps1 (lane tl u : BitVec 64) : BitVec 64 := add32 (sel (scmpi .eq .b lane 0) (i32 0) u) tl
abbrev psk (lane s u : BitVec 64) (k : Int) : BitVec 64 :=
  add32 s (sel (scmpi .gt .u lane k) u (i32 0))

/-- The inclusive prefix sum of the tile counts that the five `up` shuffles build. -/
abbrev prefixOf (lane tl u1 u2 u4 u8 u16 : BitVec 64) : BitVec 64 :=
  psk lane (psk lane (psk lane (psk lane (ps1 lane tl u1) u2 1) u4 3) u8 7) u16 15

/-- The condition of skipping a lane's tile count in the first round. -/
@[expose] def skipFirst (p : Params) (L : Launch) (g : Nat) : Bool :=
  !(scmpi .ne .b (laneW L g) 31 && scmp .lt .s (laneW L g) (BitVec.ofNat 64 p.batch))

/-- The request a loop round's lane reads. -/
abbrev reqOf (L : Launch) (g : Nat) (grp : BitVec 64) : BitVec 64 :=
  add32 (addi grp 31) (laneW L g)

/-- The condition of skipping a loop round's tile count. -/
@[expose] def skipLoop (p : Params) (L : Launch) (g : Nat) (late : Bool) (grp : BitVec 64) :
    Bool :=
  scmpi .eq .b (laneW L g) 31 || scmp .ge .s (reqOf L g grp) (batchOf p late)

/-- The scheduler scan state recorded across passes. -/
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

/-- The tile count computed from the next lane's offset `x` in scan `k`. -/
@[expose] def tlOf (p : Params) (L : Launch) (g : Nat) (k : Scan) (d : SchedD) (x : BitVec 64) :
    BitVec 64 :=
  match k with
  | .first | .second => sel (skipFirst p L g) (i32 0) (tilesOf x d.w)
  | .loop => sel (skipLoop p L g false d.grp) (i32 0) (tilesOf x d.w)
  | .loop2 => sel (skipLoop p L g true d.grp) (i32 0) (tilesOf x d.w)

/-- The lane's prefix sum of the round. -/
abbrev prefixD (L : Launch) (g : Nat) (d : SchedD) : BitVec 64 :=
  prefixOf (laneW L g) d.tl d.u1 d.u2 d.u4 d.u8 d.u16

/-- The partial sum at `up` step `j`. -/
@[expose] def partialAt (L : Launch) (g : Nat) (d : SchedD) : Fin 5 → BitVec 64
  | 0 => d.tl
  | 1 => ps1 (laneW L g) d.tl d.u1
  | 2 => psk (laneW L g) (ps1 (laneW L g) d.tl d.u1) d.u2 1
  | 3 => psk (laneW L g) (psk (laneW L g) (ps1 (laneW L g) d.tl d.u1) d.u2 1) d.u4 3
  | 4 => psk (laneW L g)
      (psk (laneW L g) (psk (laneW L g) (ps1 (laneW L g) d.tl d.u1) d.u2 1) d.u4 3) d.u8 7

/-- The chosen request index (`gx + popc bal`). -/
abbrev chosen (d : SchedD) : BitVec 64 := add32 d.gx (popc d.bal)

/-- Chosen request's coordinates and division operands. -/
structure Coords where
  row : BitVec 64
  head : BitVec 64
  n1 : BitVec 64
  d1 : BitVec 64
  n2 : BitVec 64
  d2 : BitVec 64

/-- The chosen request's coordinates as the correction warps compute them. -/
@[expose] def coords (p : Params) (L : Launch) (g : Nat) (d : SchedD) : Coords :=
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

/-- The chosen request's row offset. -/
@[expose] def rowOff (p : Params) (L : Launch) (g : Nat) (c : SchedD) : BitVec 64 :=
  let co := coords p L g c
  add32 c.nt (not32 (fdiv co.n2 co.d2))

/-- The 64-bit sign-extended head index. -/
abbrev headW (p : Params) (L : Launch) (g : Nat) (c : SchedD) : BitVec 64 :=
  truncBits 64 (cvtIntBits false .s 64 .s 32 (truncBits 32 (coords p L g c).head))

/-- The thread index as `%tid.x` reads it, and the row of the thread (`tid & 127`). -/
abbrev tidW (L : Launch) (g : Nat) : BitVec 64 :=
  truncBits 32 (BitVec.ofNat 64 ((L.tidOf g).get .x))
abbrev rowW (L : Launch) (g : Nat) : BitVec 64 := andi (tidW L g) 127

/-- The warp's two named barriers with its softmax warp. -/
abbrev nb0W (L : Launch) (g : Nat) : BitVec 64 :=
  addi (andi (BitVec.ofNat 64 (g % L.block / 32)) 3) 3
abbrev nb1W (L : Launch) (g : Nat) : BitVec 64 :=
  addi (andi (BitVec.ofNat 64 (g % L.block / 32)) 3) 7

/-- Row statistics address, TMEM addresses, and output staging addresses. -/
abbrev statW (L : Launch) (g : Nat) : BitVec 64 := add32 (sbW L) (shl (rowW L g) 2)
abbrev quarter (L : Launch) (g : Nat) : BitVec 64 := shru (rowW L g) 5
abbrev tm0 (L : Launch) (g : Nat) : BitVec 64 := ori (shl (quarter L g) 21) 256
abbrev tm1 (L : Launch) (g : Nat) : BitVec 64 := ori (shl (quarter L g) 21) 384
abbrev stg0 (L : Launch) (g : Nat) : BitVec 64 :=
  add32 (sbW L) (r32 (shl (quarter L g) 12) ||| r32 (andi (shl (tidW L g) 7) 3968))
abbrev stg1 (L : Launch) (g : Nat) : BitVec 64 := addi (stg0 L g) 3072

/-! ### Site PCs -/

/-- The program counter of rescale load `c` of stage `st`, and of its store. -/
@[expose] def rldPc (st : Fin 2) (c : Fin 8) : Nat :=
  8012 + 219 * st.val + if c.val = 0 then 0 else 27 + 26 * (c.val - 1)
@[expose] def rstPc (st : Fin 2) (c : Fin 8) : Nat := rldPc st c + if c.val = 0 then 26 else 25

/-- The program counter of final load `j` of stage `st`. -/
@[expose] def fldPc (st : Fin 2) (j : Fin 16) : Nat :=
  296 * st.val + [8480, 8499, 8518, 8537, 8555, 8572, 8589, 8606, 8623, 8640, 8657, 8674, 8691,
    8708, 8725, 8742].getD j.val 0

/-- The distance from final store 0 of a chunk to its store 1. -/
@[expose] def fstGap (j : Fin 16) : Nat := if j.val < 4 then 4 else 3

@[expose] def Site.pc : Site → Nat
  | .setmax => 7746
  | .bar1 => 7747
  | .arr k => 7752 + 2 * k.val
  | .word k => match k with | .first => 7761 | .loop => 7821 | .second => 9089 | .loop2 => 9144
  | .down k => match k with | .first => 7762 | .loop => 7823 | .second => 9090 | .loop2 => 9146
  | .up k j => match k with
    | .first => 7781 + 4 * j.val | .loop => 7844 + 3 * j.val
    | .second => 9110 + 3 * j.val | .loop2 => 9167 + 3 * j.val
  | .total k => match k with | .first => 7801 | .loop => 7859 | .second => 9125 | .loop2 => 9182
  | .vote l => if l then 9194 else 7873
  | .pre l => if l then 9199 else 7880
  | .tiles l => if l then 9200 else 7884
  | .q0 => 7955
  | .q1 => 7956
  | .uk => 7959
  | .nb k => 7985 + 3 * k.val
  | .free => 7987
  | .rbar st => 8006 + 219 * st.val
  | .rscale st => 8007 + 219 * st.val
  | .rvote st => 8009 + 219 * st.val
  | .rld st c => rldPc st c
  | .rldw st c => rldPc st c
  | .rst st c => rstPc st c
  | .rwait st => 8221 + 219 * st.val
  | .rarr st k => 8223 + 219 * st.val + k.val
  | .farr0 => 8464
  | .fbar st => 8465 + 296 * st.val
  | .fsum st => 8466 + 296 * st.val
  | .fmax st => 8467 + 296 * st.val
  | .farr st => 8468 + 296 * st.val
  | .fw st k => 8473 + 296 * st.val + 3 * k.val
  | .fld st j => fldPc st j
  | .fwl st j => fldPc st j + 5
  | .fst st j h => fldPc st j + 12 + h.val * fstGap j
  | .fence st => 8758 + 296 * st.val
  | .fdone st k => 8759 + 296 * st.val + k.val
  | .lse h => 9073 + 9 * h.val
  | .wend _ => 9201
  | .barEnd _ => 9204
  | .exit _ => 9205

/-- The midway sub-steps a state may have: the elements of a vector store and the implicit wait
of a rescale load. -/
@[expose] def Site.midOk : Site → Fin 4 → Prop
  | .fst _ _ _, _ => True
  | .rldw _ _, k => k = 1
  | _, _ => False

/-! ### Floating-point payload helpers (`Sc`, `Mx`, `flN`, `fRecip`, `lseOf`) -/

/-- The real number of an `f32` payload. -/
@[expose] def fl32 (v : Value) : Option ℝ :=
  match v with
  | .float .f32 x => some x
  | _ => none

/-- The real numbers of `n` loaded elements, when each is an `f32` payload. -/
@[expose] def flN (n : Nat) (vals : List Value) : Option (Nat → ℝ) :=
  if (List.range n).all fun i => (fl32 (vals.getD i (.pred false))).isSome then
    some fun i => (fl32 (vals.getD i (.pred false))).getD 0
  else none

/-- A row maximum: an extended real below `+∞` (`-∞` on a row with no unmasked key). -/
abbrev Mx : Type := {x : EReal // x ≠ ⊤}

instance : Zero Mx := ⟨⟨((0 : ℝ) : EReal), EReal.coe_ne_top 0⟩⟩

/-- A row sum's rescale factor: a number, or the pattern of one (`0f3F800000`). -/
inductive Sc where
  | num (x : ℝ)
  | one

abbrev Sc.val : Sc → Value
  | .num x => fv x
  | .one => .bits 32 (BitVec.ofNat 64 1065353216)

abbrev Sc.pair : Sc → Value
  | .num x => fp x x
  | .one => .bits 64 (BitVec.ofNat 64 4575657222473777152)

abbrev Sc.real : Sc → ℝ
  | .num x => x
  | .one => 1

abbrev Sc.mul (y : ℝ) : Sc → ℝ
  | .num x => y * x
  | .one => y

theorem Sc.mul_eq (y : ℝ) (s : Sc) : s.mul y = y * s.real := by
  cases s <;> simp

instance : Zero Sc := ⟨.num 0⟩

/-- Safe-zero reciprocal (`1 / x` when `x ≠ 0`, else `1`). -/
@[expose] def fRecip (x : ℝ) : ℝ := if x ≠ 0 then x⁻¹ else 1

/-- The pattern of `-∞`. -/
abbrev ninf32 : Value := .bits 32 (BitVec.ofNat 64 4286578688)

/-- A row maximum as the code holds it. -/
abbrev mxVal (x : Mx) : Value := Assumption.erealValue .f32 x.1

/-- The real number of the softmax scale (`param_12`). -/
@[expose] def scaleR (p : Params) : ℝ := ((f32Value p.scaleLog2Bits).getD 0 : ℚ)

/-- The real number of the `f32` constant `0f3F317218` (`ln 2`). -/
abbrev ln2F : ℝ := 1453635 / 2097152

/-- The LSE of a row from its sum and maximum: `(scale · max + log₂ sum) · ln 2`. -/
abbrev lseOf (p : Params) (rs : ℝ) (rm : Mx) : EReal :=
  ((scaleR p : EReal) * rm.1 + (Real.logb 2 rs : ℝ)) * (ln2F : ℝ)

/-- An LSE register: the LSE when the row sum is not zero, else `-inf`. -/
abbrev lseSel (p : Params) (rs : ℝ) (rm : Mx) : Value :=
  if Assumption.erealCompare .ne (rs : EReal) (0 : ℝ) = true then
    Assumption.erealValue .f32 (lseOf p rs rm)
  else ninf32

/-! ### Abstract states (`Data.D` and `Control.D`) and erasure -/

/-- The values a data state records. -/
structure V where
  sc : SchedD := {}
  ukw : BitVec 64 := 0
  trip : BitVec 64 := 0
  s0 : Sc := 0
  s1 : Sc := 0
  b0 : BitVec 64 := 0
  b1 : BitVec 64 := 0
  xs : Nat → ℝ := fun _ => 0
  rs0 : ℝ := 0
  rm0 : Mx := 0
  rs1 : ℝ := 0
  rm1 : Mx := 0
  ys : Nat → ℝ := fun _ => 0

/-- A data state: site, recorded values, and sub-step. -/
structure D where
  site : Site
  v : V
  k : Fin 4 := 0

abbrev D.mk' (s : Site) (v : V) : D := ⟨s, v, 0⟩
abbrev D.ite (c : Bool) (a b : D) : D := if c = true then a else b

@[expose] def sOf (v : V) : Fin 2 → Sc | 0 => v.s0 | 1 => v.s1
@[expose] def bOf (v : V) : Fin 2 → BitVec 64 | 0 => v.b0 | 1 => v.b1
@[expose] def rsOf (v : V) : Fin 2 → ℝ | 0 => v.rs0 | 1 => v.rs1
@[expose] def rmOf (v : V) : Fin 2 → Mx | 0 => v.rm0 | 1 => v.rm1
@[expose] def setS (v : V) (x : Sc) : Fin 2 → V
  | 0 => { v with s0 := x } | 1 => { v with s1 := x }
@[expose] def setB (v : V) (x : BitVec 64) : Fin 2 → V
  | 0 => { v with b0 := x } | 1 => { v with b1 := x }
@[expose] def setRs (v : V) (x : ℝ) : Fin 2 → V
  | 0 => { v with rs0 := x } | 1 => { v with rs1 := x }
@[expose] def setRm (v : V) (x : Mx) : Fin 2 → V
  | 0 => { v with rm0 := x } | 1 => { v with rm1 := x }

/-- The number of K/V blocks of the tile. -/
@[expose] def blocks (p : Params) (L : Launch) (g : Nat) (v : V) : BitVec 64 :=
  min32 (ceil128 v.ukw)
    (ceil128 (addi (sub32 (add32 (shl (rowOff p L g v.sc) 8) v.ukw) (sub32 v.sc.c1 v.sc.c0)) 256))

/-- The LSE store address of the row. -/
@[expose] def lseAddr (p : Params) (L : Launch) (g : Nat) (v : V) : BitVec 64 :=
  truncBits 64
    (truncBits 64
      (truncBits 64
        (truncBits 64 (BitVec.ofNat 64 p.lseBase) +
          truncBits 64
            (if 2 ≥ 64 then 0
            else
              truncBits 64
                (truncBits 64
                  (truncBits 64
                    (truncBits 64 (headW p L g v.sc) *
                      truncBits 64 (BitVec.ofNat 64 p.lseStride) +
                      truncBits 64
                        (truncBits 64
                          (cvtIntBits false IType.s 64 IType.s 32
                            (truncBits 32 v.sc.c0))))) <<< 2)))) +
      truncBits 64
        (if 2 ≥ 64 then 0
        else
          truncBits 64
            (truncBits 64
              (truncBits 64
                (truncBits 64
                  (cvtIntBits false IType.s 64 IType.s 32
                    (truncBits 32 (shl (rowOff p L g v.sc) 8)))) |||
                truncBits 64 (truncBits 64 (truncBits 32 (rowW L g)))) <<< 2)))

namespace Control

/-- Control values: scheduler scan, used-K length, trip counter, and ballots. -/
structure V where
  sc : SchedD := {}
  ukw : BitVec 64 := 0
  trip : BitVec 64 := 0
  b0 : BitVec 64 := 0
  b1 : BitVec 64 := 0

/-- Control state: site, control values, and sub-step. -/
structure D where
  site : Site
  v : V
  k : Fin 4 := 0

@[expose] def V.scheduler (v : V) : Correction.V :=
  { sc := v.sc, ukw := v.ukw, trip := v.trip, b0 := v.b0, b1 := v.b1 }

@[expose] def D.scheduler (d : D) : Correction.D := ⟨d.site, d.v.scheduler, d.k⟩

@[expose] def erase (d : Correction.D) : D :=
  ⟨d.site, ⟨d.v.sc, d.v.ukw, d.v.trip, d.v.b0, d.v.b1⟩, d.k⟩

end Control

/-! ### Transitions (`Data.succ` and `Control.succ`) -/

@[expose] def word32 (v : Value) (f : BitVec 64 → D) : Option (Option D) :=
  match v with
  | .bits 32 x => some (some (f x))
  | _ => some none

@[expose] def real32 (v : Value) (f : ℝ → D) : Option (Option D) :=
  match v with
  | .float .f32 x => some (some (f x))
  | _ => some none

@[expose] def scale32 (v : Value) (f : Sc → D) : Option (Option D) :=
  match v with
  | .float .f32 x => some (some (f (.num x)))
  | .bits 32 x => if x = BitVec.ofNat 64 1065353216 then some (some (f .one)) else some none
  | _ => some none

open Classical in
@[expose] def max32 (v : Value) (f : Mx → D) : Option (Option D) :=
  if h : ∃ x : Mx, v = Assumption.erealValue .f32 x.1 then some (some (f h.choose)) else some none

abbrev scAt (d : D) (s : Site) (f : SchedD → SchedD) : D :=
  D.mk' s { d.v with sc := f d.v.sc }

@[expose] def scanExit (p : Params) (late : Bool) (d : D) (gx cur : BitVec 64) : D :=
  D.ite (scmp .ge .s gx (batchOf p late)) (D.mk' (.wend late) d.v)
    (scAt d (.vote late) fun c => { c with gx := gx, cur := cur })

@[expose] def loopHead (p : Params) (L : Launch) (g : Nat) (late : Bool) (d : D)
    (grp acc : BitVec 64) : D :=
  D.ite (scmp .ge .s (addi grp 31) (batchOf p late))
    (scanExit p late d (min32 (addi grp 31) (batchOf p late)) (addi (ctaW L g) 1))
    (D.ite (scmp .gt .s (reqOf L g grp) (batchOf p late))
      (scAt d (.down (loopOf late)) fun c => { c with grp := grp, acc := acc, w := i32 0 })
      (scAt d (.word (loopOf late)) fun c => { c with grp := grp, acc := acc }))

@[expose] def afterTotal (p : Params) (L : Launch) (g : Nat) (k : Scan) (d : D)
    (x : BitVec 64) : D :=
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
  if divOk co.n1 co.d1 then
    if divOk co.n2 co.d2 then
      some (D.ite (scmp .lt .s (chosen d.v.sc) (paramW p.batch)) (D.mk' .q0 d.v)
        (D.mk' (.wend false) d.v))
    else none
  else none

@[expose] def passStart (p : Params) (L : Launch) (g : Nat) (late : Bool) (d : D) : D :=
  let k : Scan := if late then .second else .first
  D.ite (scmp .gt .s (laneW L g) (if late then paramW p.batch else BitVec.ofNat 64 p.batch))
    (scAt d (.down k) fun c => { c with w := i32 0 }) (D.mk' (.word k) d.v)

@[expose] def enterRounds (p : Params) (L : Launch) (g : Nat) (d : D) : D :=
  D.ite (scmpi .lt .s (blocks p L g d.v) 2) (D.mk' .farr0 d.v)
    (D.mk' (.rbar 0) { d.v with trip := neg32 (blocks p L g d.v) })

@[expose] def roundEnd (d : D) : D :=
  let v := { d.v with trip := addi d.v.trip 1 }
  D.ite (scmpi .ne .b (addi d.v.trip 1) (-1)) (D.mk' (.rbar 0) v) (D.mk' .farr0 v)

@[expose] def afterVote (st : Fin 2) (d : D) (b : BitVec 64) : D :=
  let v := setB d.v b st
  D.ite (scmpi .eq .b b 0) (D.mk' (.rarr st 0) v) (D.mk' (.rld st 0) v)

@[expose] def afterFinal (p : Params) (L : Launch) (g : Nat) (d : D) : D :=
  let lim := sub32 (sub32 d.v.sc.c1 d.v.sc.c0) (shl (rowOff p L g d.v.sc) 8)
  D.ite (scmp .ge .s (rowW L g) lim)
    (D.ite (scmp .ge .s (rowW L g) (addi lim (-128))) (passStart p L g true d)
      (D.mk' (.lse 1) d.v))
    (D.mk' (.lse 0) d.v)

@[expose] def afterLse (p : Params) (L : Launch) (g : Nat) (d : D) : Fin 2 → D
  | 0 =>
    let lim := sub32 (sub32 d.v.sc.c1 d.v.sc.c0) (shl (rowOff p L g d.v.sc) 8)
    D.ite (scmp .ge .s (rowW L g) (addi lim (-128))) (passStart p L g true d) (D.mk' (.lse 1) d.v)
  | 1 => passStart p L g true d

/-- Data-machine successor after event `e`. -/
@[expose] def succ (p : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  let go (s : Site) : Option (Option D) := some (some (D.mk' s d.v))
  match d.site with
  | .setmax => go .bar1
  | .bar1 => go (.arr 0)
  | .arr 0 => go (.arr 1)
  | .arr 1 => some (some (passStart p L g false d))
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
        if late then some (some (scAt d (.wend true) fun c => c))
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
      | .ok v => word32 v fun x => D.mk' (.nb 0) { d.v with ukw := x }
      | .error _ => none
    | _ => none
  | .nb 0 => go .free
  | .free => go (.nb 1)
  | .nb 1 => some (some (enterRounds p L g d))
  | .rbar st => go (.rscale st)
  | .rscale st =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => scale32 v fun x => D.mk' (.rvote st) (setS d.v x st)
      | .error _ => none
    | _ => none
  | .rvote st =>
    match e.kind with
    | .vote _ _ b => some (some (afterVote st d (BitVec.ofNat 64 b.toNat)))
    | _ => none
  | .rld st c =>
    if d.k = 0 then
      match e.kind with
      | .tc (.ld _ vals _) => match flN 16 vals with
        | some xs => some (some ⟨.rldw st c, { d.v with xs := xs }, 1⟩)
        | none => some none
      | _ => none
    else some none
  | .rldw st c => if d.k = 1 then go (.rst st c) else some none
  | .rst st c => if c.val = 7 then go (.rwait st) else go (.rld st (c + 1))
  | .rwait st => go (.rarr st 0)
  | .rarr st 0 => go (.rarr st 1)
  | .rarr 0 1 => go (.rbar 1)
  | .rarr 1 1 => some (some (roundEnd d))
  | .farr0 => go (.fbar 0)
  | .fbar st => go (.fsum st)
  | .fsum st =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => real32 v fun x => D.mk' (.fmax st) (setRs d.v x st)
      | .error _ => none
    | _ => none
  | .fmax st =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => max32 v fun x => D.mk' (.farr st) (setRm d.v x st)
      | .error _ => none
    | _ => none
  | .farr st => go (.fw st 0)
  | .fw st k =>
    match e.kind with
    | .wait _ _ ok _ _ =>
      some (some (if ok then D.mk' (if k.val = 0 then .fw st 1 else .fld st 0) d.v else d))
    | _ => none
  | .fld st j =>
    match e.kind with
    | .tc (.ld _ vals _) => match flN 8 vals with
      | some ys => some (some (D.mk' (.fwl st j) { d.v with ys := ys }))
      | none => some none
    | _ => none
  | .fwl st j => go (.fst st j 0)
  | .fst st j h =>
    if d.k.val < 3 then some (some { d with k := d.k + 1 })
    else if h.val = 0 then go (.fst st j 1)
    else if j.val = 15 then go (.fence st) else go (.fld st (j + 1))
  | .fence st => go (.fdone st 0)
  | .fdone st 0 => go (.fdone st 1)
  | .fdone 0 1 => go (.fbar 1)
  | .fdone 1 1 =>
    if 0 ≤ d.v.rs0 ∧ 0 ≤ d.v.rs1 then some (some (afterFinal p L g d)) else some none
  | .lse 0 => if 0 ≤ d.v.rs1 then some (some (afterLse p L g d 0)) else some none
  | .lse 1 => some (some (afterLse p L g d 1))
  | .wend late =>
    match e.kind with
    | .wait _ _ ok _ _ => some (some (if ok then D.mk' (.barEnd late) d.v else d))
    | _ => none
  | .barEnd late => go (.exit late)
  | .exit _ => none

namespace Control

/-- Control-machine successor after event `e`. -/
@[expose] def succ (p : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match d.site with
  | .rscale st => match e.kind with
    | .rd .. => some (some ⟨.rvote st, d.v, 0⟩)
    | _ => none
  | .fsum st => match e.kind with
    | .rd .. => some (some ⟨.fmax st, d.v, 0⟩)
    | _ => none
  | .fmax st => match e.kind with
    | .rd .. => some (some ⟨.farr st, d.v, 0⟩)
    | _ => none
  | .rld st c => match e.kind with
    | .tc (.ld ..) => some (some ⟨.rldw st c, d.v, 1⟩)
    | _ => none
  | .fld st j => match e.kind with
    | .tc (.ld ..) => some (some ⟨.fwl st j, d.v, 0⟩)
    | _ => none
  | .fdone 1 1 => some (some (erase (afterFinal p L g d.scheduler)))
  | .lse 0 => some (some (erase (afterLse p L g d.scheduler 0)))
  | _ => (Correction.succ p L g d.scheduler e).map (Option.map erase)

end Control

/-! ### Semantic register predicates (`Control.AtD` and `Data.DataAt`) -/

/-- The 11 startup/ABI registers kept throughout the correction role. -/
@[expose] def StartRegs (p : Params) (L : Launch) (g : Nat) (t : TState) : Prop :=
  t.regs (dstRegAt 35) = some (b32 (g % L.block / 32)) ∧
  t.regs (dstRegAt 133) = some (b32 (L.sharedBase + 192)) ∧
  t.regs (dstRegAt 131) = some (b32 (L.sharedBase + 208)) ∧
  t.regs (dstRegAt 25) = some (b32 L.sharedBase) ∧
  t.regs (dstRegAt 102) = some (b32 (L.sharedBase + 144)) ∧
  t.regs (dstRegAt 149) = some (b32 (L.sharedBase + 224)) ∧
  t.regs (dstRegAt 11) = some (b64 p.lseBase) ∧
  t.regs (dstRegAt 10) = some (b64 p.lseStride) ∧
  t.regs (dstRegAt 12) = some (b64 p.cuQBase) ∧
  t.regs (dstRegAt 13) = some (b64 p.usedKBase) ∧
  t.regs (dstRegAt 19) = some (b64 p.cuQBase)

/-- Row and arrival registers established after `bar1`. -/
@[expose] def RowBaseRegs (L : Launch) (g : Nat) (t : TState) : Prop :=
  t.regs (dstRegAt 7748) = some (w32 (tidW L g)) ∧
  t.regs (dstRegAt 7749) = some (w32 (rowW L g)) ∧
  t.regs (dstRegAt 7750) = some (sbi L 96)

/-- Row registers plus `sb + 104` (after `arr 0`) and `%laneid` (after `arr 1`). -/
@[expose] def RoleLaneRegs (L : Launch) (g : Nat) (t : TState) : Prop :=
  RowBaseRegs L g t ∧
  t.regs (dstRegAt 7753) = some (sbi L 104) ∧
  t.regs (dstRegAt 7755) = some (w32 (laneW L g))

/-- The five `up` partial-sum registers of a scan round. -/
@[expose] def PartialRegs (L : Launch) (g : Nat) (c : SchedD) (p0 p1 p2 p3 p4 : Nat)
    (j : Fin 5) (t : TState) : Prop :=
  match j.val with
  | 0 => t.regs p0 = some (w32 (partialAt L g c 0))
  | 1 => t.regs p1 = some (w32 (partialAt L g c 1))
  | 2 => t.regs p2 = some (w32 (partialAt L g c 2))
  | 3 => t.regs p3 = some (w32 (partialAt L g c 3))
  | _ => t.regs p4 = some (w32 (partialAt L g c 4))

/-- The five lane-comparison predicates of a loop/second-pass `up` sequence. -/
@[expose] def LanePredRegs (L : Launch) (g : Nat) (pc0 : Nat) (t : TState) : Prop :=
  t.regs (dstRegAt pc0) = some (.pred (scmpi .gt .u (laneW L g) 15)) ∧
  t.regs (dstRegAt (pc0 + 1)) = some (.pred (scmpi .gt .u (laneW L g) 7)) ∧
  t.regs (dstRegAt (pc0 + 2)) = some (.pred (scmpi .gt .u (laneW L g) 3)) ∧
  t.regs (dstRegAt (pc0 + 3)) = some (.pred (scmpi .gt .u (laneW L g) 1)) ∧
  t.regs (dstRegAt (pc0 + 4)) = some (.pred (scmpi .eq .b (laneW L g) 0))

/-- Scan-round registers at `.word`, `.down`, `.up`, `.total`. -/
@[expose] def ScanRegs (p : Params) (L : Launch) (g : Nat) (c : SchedD) (s : Site) (t : TState) :
    Prop :=
  match s with
  | .word .first =>
    t.regs (dstRegAt 7745) = some (b32 p.batch) ∧
    t.regs (dstRegAt 7760) = some (addrU p.cuQBase (laneW L g))
  | .down .first =>
    t.regs (dstRegAt 7745) = some (b32 p.batch) ∧
    t.regs (dstRegAt 7757) = some (w32 c.w)
  | .up .first j =>
    t.regs (dstRegAt 7745) = some (b32 p.batch) ∧
    t.regs (dstRegAt 7768) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstRegAt 7780) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 7767) = some (w32 c.tl) ∧
    PartialRegs L g c (dstRegAt 7767) (dstRegAt 7784) (dstRegAt 7788) (dstRegAt 7792)
      (dstRegAt 7796) j t
  | .total .first =>
    t.regs (dstRegAt 7745) = some (b32 p.batch) ∧
    t.regs (dstRegAt 7768) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstRegAt 7780) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 7767) = some (w32 c.tl) ∧
    t.regs (dstRegAt 7800) = some (w32 (prefixD L g c))
  | .word .loop =>
    t.regs (dstRegAt 7745) = some (b32 p.batch) ∧
    t.regs (dstRegAt 7768) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstRegAt 7780) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 7803) = some (w32 (ctaW L g)) ∧
    t.regs (dstRegAt 7807) = some (w32 (addi (ctaW L g) 1)) ∧
    t.regs (dstRegAt 7815) = some (w32 (reqOf L g c.grp)) ∧
    t.regs (dstRegAt 7809) = some (w32 c.acc) ∧
    t.regs (dstRegAt 7812) = some (w32 (min32 (addi c.grp 31) (batchOf p false))) ∧
    t.regs (dstRegAt 7820) = some (addrS p.cuQBase (reqOf L g c.grp))
  | .down .loop =>
    t.regs (dstRegAt 7745) = some (b32 p.batch) ∧
    t.regs (dstRegAt 7768) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstRegAt 7780) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 7803) = some (w32 (ctaW L g)) ∧
    t.regs (dstRegAt 7807) = some (w32 (addi (ctaW L g) 1)) ∧
    t.regs (dstRegAt 7815) = some (w32 (reqOf L g c.grp)) ∧
    t.regs (dstRegAt 7809) = some (w32 c.acc) ∧
    t.regs (dstRegAt 7812) = some (w32 (min32 (addi c.grp 31) (batchOf p false))) ∧
    t.regs (dstRegAt 7822) = some (.pred (scmpi .eq .b (laneW L g) 31)) ∧
    t.regs (dstRegAt 7817) = some (w32 c.w)
  | .up .loop j =>
    t.regs (dstRegAt 7745) = some (b32 p.batch) ∧
    t.regs (dstRegAt 7768) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstRegAt 7780) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 7803) = some (w32 (ctaW L g)) ∧
    t.regs (dstRegAt 7807) = some (w32 (addi (ctaW L g) 1)) ∧
    t.regs (dstRegAt 7809) = some (w32 c.acc) ∧
    t.regs (dstRegAt 7812) = some (w32 (min32 (addi c.grp 31) (batchOf p false))) ∧
    t.regs (dstRegAt 7767) = some (w32 c.tl) ∧
    LanePredRegs L g 7839 t ∧
    PartialRegs L g c (dstRegAt 7767) (dstRegAt 7846) (dstRegAt 7849) (dstRegAt 7852)
      (dstRegAt 7855) j t
  | .total .loop =>
    t.regs (dstRegAt 7745) = some (b32 p.batch) ∧
    t.regs (dstRegAt 7768) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstRegAt 7780) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 7803) = some (w32 (ctaW L g)) ∧
    t.regs (dstRegAt 7807) = some (w32 (addi (ctaW L g) 1)) ∧
    t.regs (dstRegAt 7809) = some (w32 c.acc) ∧
    t.regs (dstRegAt 7812) = some (w32 (min32 (addi c.grp 31) (batchOf p false))) ∧
    t.regs (dstRegAt 7767) = some (w32 c.tl) ∧
    t.regs (dstRegAt 7800) = some (w32 (prefixD L g c))
  | .word .second =>
    t.regs (dstRegAt 7768) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstRegAt 7803) = some (w32 (ctaW L g)) ∧
    t.regs (dstRegAt 7948) = some (sbi L 232) ∧
    t.regs (dstRegAt 9083) = some (w32 (paramW p.batch)) ∧
    t.regs (dstRegAt 9088) = some (addrU p.cuQBase (laneW L g))
  | .down .second =>
    t.regs (dstRegAt 7768) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstRegAt 7803) = some (w32 (ctaW L g)) ∧
    t.regs (dstRegAt 7948) = some (sbi L 232) ∧
    t.regs (dstRegAt 9083) = some (w32 (paramW p.batch)) ∧
    t.regs (dstRegAt 9085) = some (w32 c.w)
  | .up .second j =>
    t.regs (dstRegAt 7803) = some (w32 (ctaW L g)) ∧
    t.regs (dstRegAt 7948) = some (sbi L 232) ∧
    t.regs (dstRegAt 9083) = some (w32 (paramW p.batch)) ∧
    t.regs (dstRegAt 9104) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 9092) = some (w32 c.tl) ∧
    LanePredRegs L g 9105 t ∧
    PartialRegs L g c (dstRegAt 9092) (dstRegAt 9112) (dstRegAt 9115) (dstRegAt 9118)
      (dstRegAt 9121) j t
  | .total .second =>
    t.regs (dstRegAt 7803) = some (w32 (ctaW L g)) ∧
    t.regs (dstRegAt 7948) = some (sbi L 232) ∧
    t.regs (dstRegAt 9083) = some (w32 (paramW p.batch)) ∧
    t.regs (dstRegAt 9104) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 9092) = some (w32 c.tl) ∧
    t.regs (dstRegAt 9124) = some (w32 (prefixD L g c))
  | .word .loop2 =>
    t.regs (dstRegAt 7803) = some (w32 (ctaW L g)) ∧
    t.regs (dstRegAt 7948) = some (sbi L 232) ∧
    t.regs (dstRegAt 9083) = some (w32 (paramW p.batch)) ∧
    t.regs (dstRegAt 9104) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 9130) = some (w32 (addi (ctaW L g) 1)) ∧
    t.regs (dstRegAt 9138) = some (w32 (reqOf L g c.grp)) ∧
    t.regs (dstRegAt 9132) = some (w32 c.acc) ∧
    t.regs (dstRegAt 9135) = some (w32 (min32 (addi c.grp 31) (batchOf p true))) ∧
    t.regs (dstRegAt 9143) = some (addrS p.cuQBase (reqOf L g c.grp))
  | .down .loop2 =>
    t.regs (dstRegAt 7803) = some (w32 (ctaW L g)) ∧
    t.regs (dstRegAt 7948) = some (sbi L 232) ∧
    t.regs (dstRegAt 9083) = some (w32 (paramW p.batch)) ∧
    t.regs (dstRegAt 9104) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 9130) = some (w32 (addi (ctaW L g) 1)) ∧
    t.regs (dstRegAt 9138) = some (w32 (reqOf L g c.grp)) ∧
    t.regs (dstRegAt 9132) = some (w32 c.acc) ∧
    t.regs (dstRegAt 9135) = some (w32 (min32 (addi c.grp 31) (batchOf p true))) ∧
    t.regs (dstRegAt 9145) = some (.pred (scmpi .eq .b (laneW L g) 31)) ∧
    t.regs (dstRegAt 9140) = some (w32 c.w)
  | .up .loop2 j =>
    t.regs (dstRegAt 7803) = some (w32 (ctaW L g)) ∧
    t.regs (dstRegAt 7948) = some (sbi L 232) ∧
    t.regs (dstRegAt 9083) = some (w32 (paramW p.batch)) ∧
    t.regs (dstRegAt 9104) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 9130) = some (w32 (addi (ctaW L g) 1)) ∧
    t.regs (dstRegAt 9132) = some (w32 c.acc) ∧
    t.regs (dstRegAt 9135) = some (w32 (min32 (addi c.grp 31) (batchOf p true))) ∧
    t.regs (dstRegAt 9092) = some (w32 c.tl) ∧
    LanePredRegs L g 9162 t ∧
    PartialRegs L g c (dstRegAt 9092) (dstRegAt 9169) (dstRegAt 9172) (dstRegAt 9175)
      (dstRegAt 9178) j t
  | .total .loop2 =>
    t.regs (dstRegAt 7803) = some (w32 (ctaW L g)) ∧
    t.regs (dstRegAt 7948) = some (sbi L 232) ∧
    t.regs (dstRegAt 9083) = some (w32 (paramW p.batch)) ∧
    t.regs (dstRegAt 9104) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 9130) = some (w32 (addi (ctaW L g) 1)) ∧
    t.regs (dstRegAt 9132) = some (w32 c.acc) ∧
    t.regs (dstRegAt 9135) = some (w32 (min32 (addi c.grp 31) (batchOf p true))) ∧
    t.regs (dstRegAt 9092) = some (w32 c.tl) ∧
    t.regs (dstRegAt 9124) = some (w32 (prefixD L g c))
  | _ => True

/-- Tile-level control registers preserved from `.q0` through `.lse 1`. -/
@[expose] def TileRegs (p : Params) (L : Launch) (g : Nat) (v : Control.V) (t : TState) : Prop :=
  let c := v.sc
  t.regs (dstRegAt 7768) = some (.pred (skipFirst p L g)) ∧
  t.regs (dstRegAt 7803) = some (w32 (ctaW L g)) ∧
  t.regs (dstRegAt 7948) = some (sbi L 232) ∧
  t.regs (dstRegAt 7933) = some (w32 (nb0W L g)) ∧
  t.regs (dstRegAt 7934) = some (w32 (nb1W L g)) ∧
  t.regs (dstRegAt 7936) = some (w32 (statW L g)) ∧
  t.regs (dstRegAt 7937) = some (sbi L 200) ∧
  t.regs (dstRegAt 7940) = some (w32 (tm0 L g)) ∧
  t.regs (dstRegAt 7945) = some (w32 (stg0 L g)) ∧
  t.regs (dstRegAt 7946) = some (w32 (stg1 L g)) ∧
  t.regs (dstRegAt 7947) = some (w32 (andi (tidW L g) 1)) ∧
  t.regs (dstRegAt 7949) = some (w32 (tm1 L g)) ∧
  t.regs (dstRegAt 7929) = some (w32 (rowOff p L g c)) ∧
  t.regs (dstRegAt 7931) = some (.bits 64 (headW p L g c))

/-- The 14 rescale-chunk TMEM address registers and the trip counter. -/
@[expose] def RoundRegs (L : Launch) (g : Nat) (trip : BitVec 64) (t : TState) : Prop :=
  t.regs (dstRegAt 7991) = some (w32 (addi (tm0 L g) 16)) ∧
  t.regs (dstRegAt 7992) = some (w32 (addi (tm0 L g) 32)) ∧
  t.regs (dstRegAt 7993) = some (w32 (addi (tm0 L g) 48)) ∧
  t.regs (dstRegAt 7994) = some (w32 (addi (tm0 L g) 64)) ∧
  t.regs (dstRegAt 7995) = some (w32 (addi (tm0 L g) 80)) ∧
  t.regs (dstRegAt 7996) = some (w32 (addi (tm0 L g) 96)) ∧
  t.regs (dstRegAt 7997) = some (w32 (addi (tm0 L g) 112)) ∧
  t.regs (dstRegAt 7998) = some (w32 (addi (tm0 L g) 144)) ∧
  t.regs (dstRegAt 7999) = some (w32 (addi (tm0 L g) 160)) ∧
  t.regs (dstRegAt 8000) = some (w32 (addi (tm0 L g) 176)) ∧
  t.regs (dstRegAt 8001) = some (w32 (addi (tm0 L g) 192)) ∧
  t.regs (dstRegAt 8002) = some (w32 (addi (tm0 L g) 208)) ∧
  t.regs (dstRegAt 8003) = some (w32 (addi (tm0 L g) 224)) ∧
  t.regs (dstRegAt 8004) = some (w32 (addi (tm0 L g) 240)) ∧
  t.regs (dstRegAt 8005) = some (w32 trip)

/-- Final-stage control registers computed before `farr0`. -/
@[expose] def FinalControlRegs (p : Params) (L : Launch) (g : Nat) (t : TState) : Prop :=
  let a0 := addi (stg0 L g) 68608
  let sw (x : BitVec 64) : BitVec 64 := xor32 (andi (shru x 3) 112) x
  t.regs (dstRegAt 8447) = some (w32 (paramW p.scaleLog2Bits)) ∧
  t.regs (dstRegAt 8449) =
    some (w32 (sel (scmpi .eq .b (andi (tidW L g) 1) 0) (i32 16) (i32 (-16)))) ∧
  t.regs (dstRegAt 8452) =
    some (w32 (sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32)))) ∧
  t.regs (dstRegAt 8455) =
    some (w32 (sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64)))) ∧
  t.regs (dstRegAt 8459) = some (w32 (sw a0)) ∧
  t.regs (dstRegAt 8462) = some (w32 (sw (stg1 L g))) ∧
  t.regs (dstRegAt 8463) = some (w32 (i32 1))

/-- Output staging and TMEM address registers live at final chunk `(st, j, h)`. -/
@[expose] def FinalStageBase (L : Launch) (g : Nat) (st : Fin 2) : BitVec 64 :=
  let sw (x : BitVec 64) : BitVec 64 := xor32 (andi (shru x 3) 112) x
  match st.val with
  | 0 => sw (stg1 L g)
  | _ => sw (addi (stg0 L g) 68608)

@[expose] def FinalChunkAddrs (L : Launch) (g : Nat) (st : Fin 2) (j : Fin 16) (afterSt0 : Bool)
    (t : TState) : Prop :=
  let a := FinalStageBase L g st
  let d1 := sel (scmpi .eq .b (andi (tidW L g) 1) 0) (i32 16) (i32 (-16))
  let d2 := sel (scmpi .eq .b (andi (tidW L g) 2) 0) (i32 32) (i32 (-32))
  let d4 := sel (scmpi .eq .b (andi (tidW L g) 4) 0) (i32 64) (i32 (-64))
  let a1 := add32 a d2
  let a2 := add32 a d4
  let a3 := add32 a2 d2
  let tm (k : Nat) : BitVec 64 :=
    match st.val with
    | 0 => addi (tm0 L g) (8 * k)
    | _ => addi (tm0 L g) (128 + 8 * k)
  (j.val ≥ 1 → t.regs (tcAddrRegAt (fldPc st j)) = some (w32 (tm j.val))) ∧
  (j.val ≥ 1 → t.regs (memAddrRegAt (Site.pc (.fst st 1 0))) = some (w32 a1)) ∧
  (j.val ≥ 2 → t.regs (memAddrRegAt (Site.pc (.fst st 2 0))) = some (w32 a2)) ∧
  (j.val ≥ 3 → t.regs (memAddrRegAt (Site.pc (.fst st 3 0))) = some (w32 a3)) ∧
  ((j.val = 0 ∧ afterSt0 = true) ∨ j.val ≥ 1 →
    t.regs (memAddrRegAt (Site.pc (.fst st 0 1))) = some (w32 (add32 a d1))) ∧
  ((j.val = 1 ∧ afterSt0 = true) ∨ j.val ≥ 2 →
    t.regs (memAddrRegAt (Site.pc (.fst st 1 1))) = some (w32 (add32 a1 d1))) ∧
  ((j.val = 2 ∧ afterSt0 = true) ∨ j.val ≥ 3 →
    t.regs (memAddrRegAt (Site.pc (.fst st 2 1))) = some (w32 (add32 a2 d1))) ∧
  ((j.val = 3 ∧ afterSt0 = true) ∨ j.val ≥ 4 →
    t.regs (memAddrRegAt (Site.pc (.fst st 3 1))) = some (w32 (add32 a3 d1)))

/-- Site-specific control registers of `Control.AtD`. -/
@[expose] def Control.SiteRegs (p : Params) (L : Launch) (g : Nat) (d : Control.D) (t : TState) :
    Prop :=
  let v := d.v
  let c := v.sc
  match d.site with
  | .setmax | .bar1 =>
    t.regs (dstRegAt 7745) = some (b32 p.batch)
  | .arr 0 =>
    RowBaseRegs L g t ∧
    t.regs (dstRegAt 7745) = some (b32 p.batch) ∧
    t.regs (dstRegAt 7751) = some (w32 (i32 1))
  | .arr 1 =>
    RowBaseRegs L g t ∧
    t.regs (dstRegAt 7753) = some (sbi L 104) ∧
    t.regs (dstRegAt 7745) = some (b32 p.batch) ∧
    t.regs (dstRegAt 7751) = some (w32 (i32 1))
  | .word _ | .down _ | .up _ _ | .total _ =>
    RoleLaneRegs L g t ∧ ScanRegs p L g c d.site t
  | .vote false =>
    let r126 := sub32 c.cur (mul32 c.tot (headsW p))
    RoleLaneRegs L g t ∧
    t.regs (dstRegAt 7768) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstRegAt 7780) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 7803) = some (w32 (ctaW L g)) ∧
    t.regs (dstRegAt 7872) =
      some (.pred (scmp .le .s (mad32 (prefixD L g c) (headsW p) r126) (ctaW L g))) ∧
    t.regs (dstRegAt 7870) = some (w32 r126) ∧
    t.regs (dstRegAt 7812) = some (w32 c.gx) ∧
    t.regs (dstRegAt 7767) = some (w32 c.tl) ∧
    t.regs (dstRegAt 7800) = some (w32 (prefixD L g c))
  | .pre false =>
    let r126 := sub32 c.cur (mul32 c.tot (headsW p))
    RoleLaneRegs L g t ∧
    t.regs (dstRegAt 7768) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstRegAt 7780) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 7803) = some (w32 (ctaW L g)) ∧
    t.regs (dstRegAt 7870) = some (w32 r126) ∧
    t.regs (dstRegAt 7767) = some (w32 c.tl) ∧
    t.regs (dstRegAt 7800) = some (w32 (prefixD L g c)) ∧
    t.regs (dstRegAt 7874) = some (w32 (popc c.bal)) ∧
    t.regs (dstRegAt 7879) = some (w32 (addi (popc c.bal) (-1))) ∧
    t.regs (dstRegAt 7875) = some (w32 (chosen c))
  | .tiles false =>
    let r126 := sub32 c.cur (mul32 c.tot (headsW p))
    RoleLaneRegs L g t ∧
    t.regs (dstRegAt 7768) = some (.pred (skipFirst p L g)) ∧
    t.regs (dstRegAt 7780) = some (w32 (headsW p)) ∧
    t.regs (dstRegAt 7803) = some (w32 (ctaW L g)) ∧
    t.regs (dstRegAt 7870) = some (w32 r126) ∧
    t.regs (dstRegAt 7767) = some (w32 c.tl) ∧
    t.regs (dstRegAt 7874) = some (w32 (popc c.bal)) ∧
    t.regs (dstRegAt 7875) = some (w32 (chosen c)) ∧
    t.regs (dstRegAt 7881) = some (w32 c.pv) ∧
    t.regs (dstRegAt 7883) = some (w32 (paramW p.batch)) ∧
    t.regs (dstRegAt 7882) = some (w32 (paramW 800))
  | .vote true =>
    RoleLaneRegs L g t ∧
    t.regs (dstRegAt 7803) = some (w32 (ctaW L g)) ∧
    t.regs (dstRegAt 7948) = some (sbi L 232) ∧
    t.regs (dstRegAt 9193) = some (.pred (scmp .le .s (mad32 (prefixD L g c) (headsW p)
      (sub32 c.cur (mul32 c.tot (headsW p)))) (ctaW L g))) ∧
    t.regs (dstRegAt 9092) = some (w32 c.tl) ∧
    t.regs (dstRegAt 9124) = some (w32 (prefixD L g c)) ∧
    t.regs (dstRegAt 9188) = some (w32 (i32 0))
  | .pre true =>
    RoleLaneRegs L g t ∧
    t.regs (dstRegAt 7948) = some (sbi L 232) ∧
    t.regs (dstRegAt 9092) = some (w32 c.tl) ∧
    t.regs (dstRegAt 9124) = some (w32 (prefixD L g c)) ∧
    t.regs (dstRegAt 9195) = some (w32 (popc c.bal)) ∧
    t.regs (dstRegAt 9198) = some (w32 (addi (popc c.bal) (-1))) ∧
    t.regs (dstRegAt 9188) = some (w32 (i32 0))
  | .tiles true =>
    RoleLaneRegs L g t ∧
    t.regs (dstRegAt 7948) = some (sbi L 232) ∧
    t.regs (dstRegAt 9092) = some (w32 c.tl) ∧
    t.regs (dstRegAt 9195) = some (w32 (popc c.bal)) ∧
    t.regs (dstRegAt 9188) = some (w32 (i32 0))
  | .q0 =>
    RoleLaneRegs L g t ∧ TileRegs p L g v t ∧
    t.regs (dstRegAt 7953) = some (wideS (chosen c)) ∧
    t.regs (dstRegAt 7954) = some (addrS p.cuQBase (chosen c))
  | .q1 =>
    RoleLaneRegs L g t ∧ TileRegs p L g v t ∧
    t.regs (dstRegAt 7953) = some (wideS (chosen c)) ∧
    t.regs (dstRegAt 7954) = some (addrS p.cuQBase (chosen c)) ∧
    t.regs (dstRegAt 7955) = some (w32 c.c0)
  | .uk =>
    RoleLaneRegs L g t ∧ TileRegs p L g v t ∧
    t.regs (dstRegAt 7955) = some (w32 c.c0) ∧
    t.regs (dstRegAt 7957) = some (w32 (sub32 c.c1 c.c0)) ∧
    t.regs (dstRegAt 7958) = some (addrS p.usedKBase (chosen c))
  | .nb 0 =>
    RoleLaneRegs L g t ∧ TileRegs p L g v t ∧
    t.regs (dstRegAt 7955) = some (w32 c.c0) ∧
    t.regs (dstRegAt 7957) = some (w32 (sub32 c.c1 c.c0)) ∧
    t.regs (dstRegAt 7984) = some (w32 (blocks p L g v.scheduler)) ∧
    t.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g c) 8))
  | .free =>
    RoleLaneRegs L g t ∧ TileRegs p L g v t ∧
    t.regs (dstRegAt 7955) = some (w32 c.c0) ∧
    t.regs (dstRegAt 7957) = some (w32 (sub32 c.c1 c.c0)) ∧
    t.regs (dstRegAt 7984) = some (w32 (blocks p L g v.scheduler)) ∧
    t.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g c) 8)) ∧
    t.regs (dstRegAt 7986) = some (w32 (i32 1))
  | .nb 1 =>
    RoleLaneRegs L g t ∧ TileRegs p L g v t ∧
    t.regs (dstRegAt 7955) = some (w32 c.c0) ∧
    t.regs (dstRegAt 7957) = some (w32 (sub32 c.c1 c.c0)) ∧
    t.regs (dstRegAt 7984) = some (w32 (blocks p L g v.scheduler)) ∧
    t.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g c) 8))
  | .rbar _ | .rscale _ | .rvote _ | .rld _ _ | .rldw _ _ | .rst _ _ | .rwait _ =>
    RoleLaneRegs L g t ∧ TileRegs p L g v t ∧ RoundRegs L g v.trip t ∧
    t.regs (dstRegAt 7955) = some (w32 c.c0) ∧
    t.regs (dstRegAt 7957) = some (w32 (sub32 c.c1 c.c0)) ∧
    t.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g c) 8))
  | .rarr st _ =>
    RoleLaneRegs L g t ∧ TileRegs p L g v t ∧ RoundRegs L g v.trip t ∧
    t.regs (dstRegAt 7955) = some (w32 c.c0) ∧
    t.regs (dstRegAt 7957) = some (w32 (sub32 c.c1 c.c0)) ∧
    t.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g c) 8)) ∧
    t.regs (if st.val = 0 then dstRegAt 8222 else dstRegAt 8441) = some (w32 (i32 1))
  | .farr0 | .fbar _ | .fsum _ | .fmax _ | .farr _ | .fence _ | .fdone _ _ =>
    RoleLaneRegs L g t ∧ TileRegs p L g v t ∧ FinalControlRegs p L g t ∧
    t.regs (dstRegAt 7955) = some (w32 c.c0) ∧
    t.regs (dstRegAt 7957) = some (w32 (sub32 c.c1 c.c0)) ∧
    t.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g c) 8)) ∧
    (d.site = .fence 0 ∨ d.site = .fdone 0 0 ∨ d.site = .fdone 0 1 ∨
      d.site = .fbar 1 ∨ d.site = .fsum 1 ∨ d.site = .fmax 1 ∨ d.site = .farr 1 →
      t.regs (dstRegAt 8472) = some (w32 (i32 0)))
  | .fw st _ =>
    RoleLaneRegs L g t ∧ TileRegs p L g v t ∧ FinalControlRegs p L g t ∧
    t.regs (dstRegAt 7955) = some (w32 c.c0) ∧
    t.regs (dstRegAt 7957) = some (w32 (sub32 c.c1 c.c0)) ∧
    t.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g c) 8)) ∧
    t.regs (dstRegAt 8472) = some (w32 (i32 0)) ∧
    (st.val = 1 → t.regs (dstRegAt 8768) = some (sbi L 152))
  | .fld st j | .fwl st j =>
    RoleLaneRegs L g t ∧ TileRegs p L g v t ∧ FinalControlRegs p L g t ∧
    t.regs (dstRegAt 7955) = some (w32 c.c0) ∧
    t.regs (dstRegAt 7957) = some (w32 (sub32 c.c1 c.c0)) ∧
    t.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g c) 8)) ∧
    t.regs (dstRegAt 8472) = some (w32 (i32 0)) ∧
    FinalChunkAddrs L g st j false t
  | .fst st j h =>
    RoleLaneRegs L g t ∧ TileRegs p L g v t ∧ FinalControlRegs p L g t ∧
    t.regs (dstRegAt 7955) = some (w32 c.c0) ∧
    t.regs (dstRegAt 7957) = some (w32 (sub32 c.c1 c.c0)) ∧
    t.regs (dstRegAt 7970) = some (w32 (shl (rowOff p L g c) 8)) ∧
    t.regs (dstRegAt 8472) = some (w32 (i32 0)) ∧
    FinalChunkAddrs L g st j (decide (h.val = 1)) t
  | .lse _ =>
    RoleLaneRegs L g t ∧ TileRegs p L g v t ∧ FinalControlRegs p L g t ∧
    t.regs (dstRegAt 9071) = some (.bits 64 (lseAddr p L g v.scheduler)) ∧
    t.regs (dstRegAt 9065) =
      some (w32 (sub32 (sub32 c.c1 c.c0) (shl (rowOff p L g c) 8)))
  | .wend late | .barEnd late | .exit late =>
    t.regs (dstRegAt 7948) = some (sbi L 232) ∧
    t.regs (dstRegAt 7950) = some (w32 (i32 (if late then 0 else 1)))

/-- Concrete state predicate of the correction control machine. -/
@[expose] def Control.AtD (p : Params) (L : Launch) (g : Nat) (d : Control.D) (t : TState) :
    Prop :=
  t.pc = d.site.pc ∧ t.sub = d.k.val ∧ t.acc = [] ∧ t.fault = none ∧
  StartRegs p L g t ∧ Control.SiteRegs p L g d t

/-- The correction control machine as a Pure-PCC v5.3 `SiteMachine .deferred`. -/
@[expose, reducible]
def Control.code (p : Params) (L : Launch) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g where
  D := Control.D
  init := ⟨.setmax, {}, 0⟩
  pc := (·.site.pc)
  sub := (·.k.val)
  AtD := Control.AtD p L g
  atD_pc h := h.1
  atD_fault h := h.2.2.2.1
  guardOk _ g := g = none
  guardOk_sound _ h := by subst h; rfl
  inv := fun d => d.k = 0 ∨ d.site.midOk d.k
  next := Control.succ p L g

/-! ### Data-machine semantic register predicate (`Data.DataAt`) -/

/-- Semantic rescale stage registers: scale, scale-pair, and `< 1` predicate. -/
@[expose] def rScaleRegAt (st : Fin 2) : Nat := dstRegAt (Site.pc (.rscale st))
@[expose] def rScalePredAt (st : Fin 2) : Nat := dstRegAt (Site.pc (.rscale st) + 1)
@[expose] def rPairRegAt (st : Fin 2) : Nat := dstRegAt (if st.val = 0 then 8021 else 8240)

/-- Semantic final stage registers: row sum, row max, nonzero pred, reciprocal, reciprocal pair. -/
@[expose] def fSumRegAt (st : Fin 2) : Nat := dstRegAt (Site.pc (.fsum st))
@[expose] def fMaxRegAt (st : Fin 2) : Nat := dstRegAt (Site.pc (.fmax st))
@[expose] def fNePredAt (st : Fin 2) : Nat := dstRegAt (Site.pc (.farr st) + 1)
@[expose] def fRecipRegAt (st : Fin 2) : Nat := dstRegAt (Site.pc (.farr st) + 3)
@[expose] def fRecipPairAt (st : Fin 2) : Nat := dstRegAt (Site.pc (.fld st 0) - 1)

/-- Data-register predicate layered over `Control.AtD` by `SiteMachine.Over`. -/
@[expose] def DataAt (p : Params) (_L : Launch) (_g : Nat) (d : D) (t : TState) : Prop :=
  let v := d.v
  match d.site with
  | .rvote st =>
    t.regs (rScaleRegAt st) = some (sOf v st).val ∧
    t.regs (rScalePredAt st) =
      some (.pred (Assumption.erealCompare .lt ((sOf v st).real : EReal) (1 : ℝ)))
  | .rld st c =>
    t.regs (rScaleRegAt st) = some (sOf v st).val ∧
    (c.val > 0 → t.regs (rPairRegAt st) = some (sOf v st).pair)
  | .rldw st c =>
    t.regs (rScaleRegAt st) = some (sOf v st).val ∧
    (c.val > 0 → t.regs (rPairRegAt st) = some (sOf v st).pair) ∧
    (∀ i : Fin 16, t.regs (tcDstRegAt (rldPc st c) i.val) = some (fv (v.xs i.val)))
  | .rst st c =>
    t.regs (rScaleRegAt st) = some (sOf v st).val ∧
    t.regs (rPairRegAt st) = some (sOf v st).pair ∧
    (∀ i : Fin 8,
      t.regs (tcSrcRegAt (rstPc st c) (2 * i.val)) =
        some (fv ((sOf v st).mul (v.xs (2 * i.val)))) ∧
      t.regs (tcSrcRegAt (rstPc st c) (2 * i.val + 1)) =
        some (fv ((sOf v st).mul (v.xs (2 * i.val + 1)))))
  | .fmax 0 =>
    t.regs (fSumRegAt 0) = some (fv v.rs0)
  | .farr 0 =>
    t.regs (fSumRegAt 0) = some (fv v.rs0) ∧
    t.regs (fMaxRegAt 0) = some (mxVal v.rm0)
  | .fw 0 _ =>
    t.regs (fSumRegAt 0) = some (fv v.rs0) ∧
    t.regs (fMaxRegAt 0) = some (mxVal v.rm0) ∧
    t.regs (fNePredAt 0) = some (.pred (Assumption.erealCompare .ne (v.rs0 : EReal) (0 : ℝ))) ∧
    t.regs (fRecipRegAt 0) = some (fv (fRecip v.rs0))
  | .fld 0 _ =>
    t.regs (fSumRegAt 0) = some (fv v.rs0) ∧
    t.regs (fMaxRegAt 0) = some (mxVal v.rm0) ∧
    t.regs (fNePredAt 0) = some (.pred (Assumption.erealCompare .ne (v.rs0 : EReal) (0 : ℝ))) ∧
    t.regs (fRecipPairAt 0) = some (fp (fRecip v.rs0) (fRecip v.rs0))
  | .fwl 0 j =>
    t.regs (fSumRegAt 0) = some (fv v.rs0) ∧
    t.regs (fMaxRegAt 0) = some (mxVal v.rm0) ∧
    t.regs (fNePredAt 0) = some (.pred (Assumption.erealCompare .ne (v.rs0 : EReal) (0 : ℝ))) ∧
    t.regs (fRecipPairAt 0) = some (fp (fRecip v.rs0) (fRecip v.rs0)) ∧
    t.regs (dstRegAt (fldPc 0 j + 1)) = some (fp (v.ys 6) (v.ys 7)) ∧
    t.regs (dstRegAt (fldPc 0 j + 2)) = some (fp (v.ys 4) (v.ys 5)) ∧
    t.regs (dstRegAt (fldPc 0 j + 3)) = some (fp (v.ys 2) (v.ys 3)) ∧
    t.regs (dstRegAt (fldPc 0 j + 4)) = some (fp (v.ys 0) (v.ys 1))
  | .fst 0 j 0 =>
    let r := fRecip v.rs0
    t.regs (fSumRegAt 0) = some (fv v.rs0) ∧
    t.regs (fMaxRegAt 0) = some (mxVal v.rm0) ∧
    t.regs (fNePredAt 0) = some (.pred (Assumption.erealCompare .ne (v.rs0 : EReal) (0 : ℝ))) ∧
    t.regs (fRecipPairAt 0) = some (fp r r) ∧
    t.regs (dstRegAt (fldPc 0 j + 8)) = some (fp (v.ys 4 * r) (v.ys 5 * r)) ∧
    t.regs (dstRegAt (fldPc 0 j + 9)) = some (fp (v.ys 6 * r) (v.ys 7 * r)) ∧
    t.regs (memSrcRegAt (Site.pc (.fst 0 j 0)) 0) = some (fv (v.ys 0 * r)) ∧
    t.regs (memSrcRegAt (Site.pc (.fst 0 j 0)) 1) = some (fv (v.ys 1 * r)) ∧
    t.regs (memSrcRegAt (Site.pc (.fst 0 j 0)) 2) = some (fv (v.ys 2 * r)) ∧
    t.regs (memSrcRegAt (Site.pc (.fst 0 j 0)) 3) = some (fv (v.ys 3 * r))
  | .fst 0 j 1 =>
    let r := fRecip v.rs0
    t.regs (fSumRegAt 0) = some (fv v.rs0) ∧
    t.regs (fMaxRegAt 0) = some (mxVal v.rm0) ∧
    t.regs (fNePredAt 0) = some (.pred (Assumption.erealCompare .ne (v.rs0 : EReal) (0 : ℝ))) ∧
    t.regs (fRecipPairAt 0) = some (fp r r) ∧
    t.regs (memSrcRegAt (Site.pc (.fst 0 j 1)) 0) = some (fv (v.ys 4 * r)) ∧
    t.regs (memSrcRegAt (Site.pc (.fst 0 j 1)) 1) = some (fv (v.ys 5 * r)) ∧
    t.regs (memSrcRegAt (Site.pc (.fst 0 j 1)) 2) = some (fv (v.ys 6 * r)) ∧
    t.regs (memSrcRegAt (Site.pc (.fst 0 j 1)) 3) = some (fv (v.ys 7 * r))
  | .fence 0 | .fdone 0 _ | .fbar 1 | .fsum 1 =>
    t.regs (fSumRegAt 0) = some (fv v.rs0) ∧
    t.regs (fMaxRegAt 0) = some (mxVal v.rm0) ∧
    t.regs (fNePredAt 0) = some (.pred (Assumption.erealCompare .ne (v.rs0 : EReal) (0 : ℝ)))
  | .fmax 1 =>
    t.regs (fSumRegAt 0) = some (fv v.rs0) ∧
    t.regs (fMaxRegAt 0) = some (mxVal v.rm0) ∧
    t.regs (fNePredAt 0) = some (.pred (Assumption.erealCompare .ne (v.rs0 : EReal) (0 : ℝ))) ∧
    t.regs (fSumRegAt 1) = some (fv v.rs1)
  | .farr 1 =>
    t.regs (fSumRegAt 0) = some (fv v.rs0) ∧
    t.regs (fMaxRegAt 0) = some (mxVal v.rm0) ∧
    t.regs (fNePredAt 0) = some (.pred (Assumption.erealCompare .ne (v.rs0 : EReal) (0 : ℝ))) ∧
    t.regs (fSumRegAt 1) = some (fv v.rs1) ∧
    t.regs (fMaxRegAt 1) = some (mxVal v.rm1)
  | .fw 1 _ =>
    t.regs (fSumRegAt 0) = some (fv v.rs0) ∧
    t.regs (fMaxRegAt 0) = some (mxVal v.rm0) ∧
    t.regs (fNePredAt 0) = some (.pred (Assumption.erealCompare .ne (v.rs0 : EReal) (0 : ℝ))) ∧
    t.regs (fSumRegAt 1) = some (fv v.rs1) ∧
    t.regs (fMaxRegAt 1) = some (mxVal v.rm1) ∧
    t.regs (fRecipRegAt 1) = some (fv (fRecip v.rs1))
  | .fld 1 _ =>
    t.regs (fSumRegAt 0) = some (fv v.rs0) ∧
    t.regs (fMaxRegAt 0) = some (mxVal v.rm0) ∧
    t.regs (fNePredAt 0) = some (.pred (Assumption.erealCompare .ne (v.rs0 : EReal) (0 : ℝ))) ∧
    t.regs (fSumRegAt 1) = some (fv v.rs1) ∧
    t.regs (fMaxRegAt 1) = some (mxVal v.rm1) ∧
    t.regs (fRecipPairAt 1) = some (fp (fRecip v.rs1) (fRecip v.rs1))
  | .fwl 1 j =>
    t.regs (fSumRegAt 0) = some (fv v.rs0) ∧
    t.regs (fMaxRegAt 0) = some (mxVal v.rm0) ∧
    t.regs (fNePredAt 0) = some (.pred (Assumption.erealCompare .ne (v.rs0 : EReal) (0 : ℝ))) ∧
    t.regs (fSumRegAt 1) = some (fv v.rs1) ∧
    t.regs (fMaxRegAt 1) = some (mxVal v.rm1) ∧
    t.regs (fRecipPairAt 1) = some (fp (fRecip v.rs1) (fRecip v.rs1)) ∧
    t.regs (dstRegAt (fldPc 1 j + 1)) = some (fp (v.ys 6) (v.ys 7)) ∧
    t.regs (dstRegAt (fldPc 1 j + 2)) = some (fp (v.ys 4) (v.ys 5)) ∧
    t.regs (dstRegAt (fldPc 1 j + 3)) = some (fp (v.ys 2) (v.ys 3)) ∧
    t.regs (dstRegAt (fldPc 1 j + 4)) = some (fp (v.ys 0) (v.ys 1))
  | .fst 1 j 0 =>
    let r := fRecip v.rs1
    t.regs (fSumRegAt 0) = some (fv v.rs0) ∧
    t.regs (fMaxRegAt 0) = some (mxVal v.rm0) ∧
    t.regs (fNePredAt 0) = some (.pred (Assumption.erealCompare .ne (v.rs0 : EReal) (0 : ℝ))) ∧
    t.regs (fSumRegAt 1) = some (fv v.rs1) ∧
    t.regs (fMaxRegAt 1) = some (mxVal v.rm1) ∧
    t.regs (fRecipPairAt 1) = some (fp r r) ∧
    t.regs (dstRegAt (fldPc 1 j + 8)) = some (fp (v.ys 4 * r) (v.ys 5 * r)) ∧
    t.regs (dstRegAt (fldPc 1 j + 9)) = some (fp (v.ys 6 * r) (v.ys 7 * r)) ∧
    t.regs (memSrcRegAt (Site.pc (.fst 1 j 0)) 0) = some (fv (v.ys 0 * r)) ∧
    t.regs (memSrcRegAt (Site.pc (.fst 1 j 0)) 1) = some (fv (v.ys 1 * r)) ∧
    t.regs (memSrcRegAt (Site.pc (.fst 1 j 0)) 2) = some (fv (v.ys 2 * r)) ∧
    t.regs (memSrcRegAt (Site.pc (.fst 1 j 0)) 3) = some (fv (v.ys 3 * r))
  | .fst 1 j 1 =>
    let r := fRecip v.rs1
    t.regs (fSumRegAt 0) = some (fv v.rs0) ∧
    t.regs (fMaxRegAt 0) = some (mxVal v.rm0) ∧
    t.regs (fNePredAt 0) = some (.pred (Assumption.erealCompare .ne (v.rs0 : EReal) (0 : ℝ))) ∧
    t.regs (fSumRegAt 1) = some (fv v.rs1) ∧
    t.regs (fMaxRegAt 1) = some (mxVal v.rm1) ∧
    t.regs (fRecipPairAt 1) = some (fp r r) ∧
    t.regs (memSrcRegAt (Site.pc (.fst 1 j 1)) 0) = some (fv (v.ys 4 * r)) ∧
    t.regs (memSrcRegAt (Site.pc (.fst 1 j 1)) 1) = some (fv (v.ys 5 * r)) ∧
    t.regs (memSrcRegAt (Site.pc (.fst 1 j 1)) 2) = some (fv (v.ys 6 * r)) ∧
    t.regs (memSrcRegAt (Site.pc (.fst 1 j 1)) 3) = some (fv (v.ys 7 * r))
  | .fence 1 | .fdone 1 _ =>
    t.regs (fSumRegAt 0) = some (fv v.rs0) ∧
    t.regs (fMaxRegAt 0) = some (mxVal v.rm0) ∧
    t.regs (fNePredAt 0) = some (.pred (Assumption.erealCompare .ne (v.rs0 : EReal) (0 : ℝ))) ∧
    t.regs (fSumRegAt 1) = some (fv v.rs1) ∧
    t.regs (fMaxRegAt 1) = some (mxVal v.rm1)
  | .lse 0 =>
    t.regs (dstRegAt 9064) = some (lseSel p v.rs0 v.rm0) ∧
    t.regs (fSumRegAt 1) = some (fv v.rs1) ∧
    t.regs (fMaxRegAt 1) = some (mxVal v.rm1)
  | .lse 1 =>
    t.regs (dstRegAt 9078) = some (lseSel p v.rs1 v.rm1)
  | _ => True

/-- Concrete state predicate of the correction data machine. -/
@[expose] def Data.AtD (p : Params) (L : Launch) (g : Nat) (d : D) (t : TState) : Prop :=
  Control.AtD p L g (Control.erase d) t ∧ DataAt p L g d t

/-- The correction data machine as a Pure-PCC v5.3 `SiteMachine .deferred`. -/
@[expose, reducible]
def Data.code (p : Params) (L : Launch) (g : Nat) :
    SiteMachine .deferred kernel Assumptions.all L g where
  D := D
  init := D.mk' .setmax {}
  pc := (·.site.pc)
  sub := (·.k.val)
  AtD := Data.AtD p L g
  atD_pc h := h.1.1
  atD_fault h := h.1.2.2.2.1
  guardOk _ g := g = none
  guardOk_sound _ h := by subst h; rfl
  inv := fun d => d.k = 0 ∨ d.site.midOk d.k
  next := succ p L g

/-! ### `SiteMachine.Over` and `SiteMachine.Erases` (`Data.code` over `Control.code`) -/

private theorem erase_ite (c : Bool) (a b : D) :
    Control.erase (D.ite c a b) = if c = true then Control.erase a else Control.erase b := by
  cases c <;> rfl

private theorem erase_afterTotal {p : Params} {L : Launch} {g : Nat} {k : Scan} {d : D}
    {x : BitVec 64} :
    Control.erase (afterTotal p L g k d x) =
      Control.erase (afterTotal p L g k (Control.erase d).scheduler x) := by
  have hsc : (Control.erase d).scheduler.v.sc = d.v.sc := rfl
  cases k <;>
    simp only [afterTotal, loopHead, scanExit, scAt, hsc, D.mk', D.ite] <;>
    split_ifs <;> rfl

private theorem erase_afterTiles {p : Params} {L : Launch} {g : Nat} {d : D} {x : BitVec 64} :
    (afterTiles p L g d x).map Control.erase =
      (afterTiles p L g (Control.erase d).scheduler x).map Control.erase := by
  have hsc : (Control.erase d).scheduler.v.sc = d.v.sc := rfl
  simp only [afterTiles, hsc, D.mk', D.ite]
  split_ifs <;> rfl

private theorem erase_enterRounds {p : Params} {L : Launch} {g : Nat} {d : D} :
    Control.erase (enterRounds p L g d) =
      Control.erase (enterRounds p L g (Control.erase d).scheduler) := by
  have hb : blocks p L g (Control.erase d).scheduler.v = blocks p L g d.v := rfl
  simp only [enterRounds, hb, D.mk', D.ite]
  split_ifs <;> rfl

private theorem erase_roundEnd {d : D} :
    Control.erase (roundEnd d) = Control.erase (roundEnd (Control.erase d).scheduler) := by
  have ht : (Control.erase d).scheduler.v.trip = d.v.trip := rfl
  simp only [roundEnd, ht, D.mk', D.ite]
  split_ifs <;> rfl

private theorem erase_afterVote {st : Fin 2} {d : D} {b : BitVec 64} :
    Control.erase (afterVote st d b) =
      Control.erase (afterVote st (Control.erase d).scheduler b) := by
  fin_cases st <;>
    simp only [afterVote, setB, D.mk', D.ite, Control.erase, Control.D.scheduler,
      Control.V.scheduler] <;> split_ifs <;> rfl

private theorem erase_afterFinal {p : Params} {L : Launch} {g : Nat} {d : D} :
    Control.erase (afterFinal p L g d) =
      Control.erase (afterFinal p L g (Control.erase d).scheduler) := by
  simp only [afterFinal, passStart, scAt, D.mk', D.ite, Control.erase, Control.D.scheduler,
    Control.V.scheduler]
  split_ifs <;> rfl

private theorem erase_afterLse {p : Params} {L : Launch} {g : Nat} {d : D} {h : Fin 2} :
    Control.erase (afterLse p L g d h) =
      Control.erase (afterLse p L g (Control.erase d).scheduler h) := by
  fin_cases h <;>
    simp only [afterLse, passStart, scAt, D.mk', D.ite, Control.erase, Control.D.scheduler,
      Control.V.scheduler] <;> split_ifs <;> rfl

private theorem erase_passStart {p : Params} {L : Launch} {g : Nat} {late : Bool} {d : D} :
    Control.erase (passStart p L g late d) =
      Control.erase (passStart p L g late (Control.erase d).scheduler) := by
  simp only [passStart, scAt, D.mk', D.ite, Control.erase, Control.D.scheduler,
    Control.V.scheduler]
  split_ifs <;> rfl

private theorem word32_erase {v : Value} {f g : BitVec 64 → D}
    (hfg : ∀ x, Control.erase (f x) = Control.erase (g x)) :
    (word32 v f).map (Option.map Control.erase) =
      (word32 v g).map (Option.map Control.erase) := by
  cases v with
  | bits w x =>
    by_cases hw : w = 32
    · subst hw; simp [word32, hfg]
    · simp [word32, hw]
  | _ => rfl

private theorem erase_tiles {p : Params} {L : Launch} {g : Nat} {late : Bool} {v : V} {k : Fin 4}
    {e : Event} :
    (succ p L g (Control.erase ⟨.tiles late, v, k⟩).scheduler e).map
        (Option.map Control.erase) =
      (succ p L g ⟨.tiles late, v, k⟩ e).map (Option.map Control.erase) := by
  dsimp only [Control.erase, Control.D.scheduler, Control.V.scheduler, succ]
  cases e.kind <;> try rfl
  rename_i m s a b v' ok
  dsimp only
  split
  · rename_i _ x
    cases late
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_map]
      have h1 := erase_afterTiles (p := p) (L := L) (g := g) (d := ⟨.tiles false, v, k⟩) (x := x)
      let d0 : D := (Control.erase ⟨.tiles false, v, k⟩).scheduler
      change (afterTiles p L g d0 x).map (Option.map Control.erase ∘ some) =
        (afterTiles p L g ⟨.tiles false, v, k⟩ x).map (Option.map Control.erase ∘ some)
      cases ha : afterTiles p L g ⟨.tiles false, v, k⟩ x <;>
        cases hb : afterTiles p L g d0 x <;>
        simp_all [d0]
    · simp [Control.erase, scAt, D.mk']
  · rfl

set_option maxRecDepth 2048 in
/-- `Data.code` erases to `Control.code` via `Control.erase`. -/
theorem Data.erases (p : Params) (L : Launch) (g : Nat) :
    SiteMachine.Erases (Data.code p L g) (Control.code p L g) Control.erase where
  init := rfl
  next {d e d'} hn := by
    change succ p L g d e = some (some d') at hn
    change Control.succ p L g (Control.erase d) e = some (some (Control.erase d'))
    rcases d with ⟨s, v, k⟩
    cases s with
    | rscale st =>
      simp only [succ] at hn
      cases hk : e.kind <;> rw [hk] at hn <;> try cases hn
      simp only [Control.succ, Control.erase, hk, Option.some.injEq]
      rename_i a bs
      dsimp only at hn
      cases hr : rebuild 3 bs <;> rw [hr] at hn
      · cases hn
      · rename_i val
        dsimp only [scale32] at hn
        split at hn
        · cases hn; fin_cases st <;> rfl
        · split at hn
          · cases hn; fin_cases st <;> rfl
          · cases hn
        · cases hn
    | fsum st =>
      simp only [succ] at hn
      cases hk : e.kind <;> rw [hk] at hn <;> try cases hn
      simp only [Control.succ, Control.erase, hk, Option.some.injEq]
      rename_i a bs
      dsimp only at hn
      cases hr : rebuild 3 bs <;> rw [hr] at hn
      · cases hn
      · rename_i val
        dsimp only [real32] at hn
        split at hn
        · cases hn; fin_cases st <;> rfl
        · cases hn
    | fmax st =>
      simp only [succ] at hn
      cases hk : e.kind <;> rw [hk] at hn <;> try cases hn
      simp only [Control.succ, Control.erase, hk, Option.some.injEq]
      rename_i a bs
      dsimp only at hn
      cases hr : rebuild 3 bs <;> rw [hr] at hn
      · cases hn
      · rename_i val
        dsimp only at hn
        simp only [max32] at hn
        split at hn
        · cases hn; fin_cases st <;> rfl
        · cases hn
    | rld st c =>
      simp only [succ] at hn
      split at hn
      · cases hk : e.kind <;> rw [hk] at hn <;> try cases hn
        rename_i tc
        cases tc <;> simp only at hn <;> try cases hn
        rename_i a vals sh
        cases hf : flN 16 vals <;> rw [hf] at hn
        · cases hn
        · cases hn; simp [Control.succ, Control.erase, hk]
      · cases hn
    | fld st j =>
      simp only [succ] at hn
      cases hk : e.kind <;> rw [hk] at hn <;> try cases hn
      rename_i tc
      cases tc <;> simp only at hn <;> try cases hn
      rename_i a vals sh
      cases hf : flN 8 vals <;> rw [hf] at hn
      · cases hn
      · cases hn; simp [Control.succ, Control.erase, hk]
    | fdone st h =>
      fin_cases st <;> fin_cases h
      · cases hn; rfl
      · cases hn; rfl
      · cases hn; rfl
      · simp only [succ] at hn
        split at hn
        · cases hn
          simp only [Control.succ]
          exact congrArg (some ∘ some) erase_afterFinal.symm
        · cases hn
    | lse h =>
      fin_cases h
      · simp only [succ] at hn
        split at hn
        · cases hn
          simp only [Control.succ]
          exact congrArg (some ∘ some) erase_afterLse.symm
        · cases hn
      · cases hn
        simp only [Control.succ, succ]
        exact congrArg (some ∘ some) erase_afterLse.symm
    | setmax | bar1 | free | rbar _ | rwait _ | farr0 | fbar _ | farr _ | fwl _ _
    | fence _ | barEnd _ =>
      cases hn; rfl
    | exit _ =>
      cases hn
    | arr m =>
      fin_cases m
      · cases hn; rfl
      · cases hn; simp only [Control.succ, succ]
        exact congrArg (some ∘ some) erase_passStart.symm
    | nb m =>
      fin_cases m
      · cases hn; rfl
      · cases hn; simp only [Control.succ, succ]
        exact congrArg (some ∘ some) erase_enterRounds.symm
    | rarr st m =>
      fin_cases st <;> fin_cases m
      · cases hn; rfl
      · cases hn; rfl
      · cases hn; rfl
      · cases hn; simp only [Control.succ, succ]
        exact congrArg (some ∘ some) erase_roundEnd.symm
    | word sc =>
      simp only [Control.succ]
      have hcomm : (succ p L g (Control.erase ⟨.word sc, v, k⟩).scheduler e).map
          (Option.map Control.erase) =
          (succ p L g ⟨.word sc, v, k⟩ e).map (Option.map Control.erase) := by
        dsimp only [Control.erase, Control.D.scheduler, Control.V.scheduler, succ]
        cases e.kind <;> try rfl
        rename_i a bs; dsimp only; cases rebuild 3 bs <;> try rfl
        dsimp only; apply word32_erase; intro _; rfl
      rw [hcomm, hn]; rfl
    | down sc =>
      simp only [Control.succ]
      have hcomm : (succ p L g (Control.erase ⟨.down sc, v, k⟩).scheduler e).map
          (Option.map Control.erase) =
          (succ p L g ⟨.down sc, v, k⟩ e).map (Option.map Control.erase) := by
        dsimp only [Control.erase, Control.D.scheduler, Control.V.scheduler, succ]
        cases e.kind <;> try rfl
        apply word32_erase; intro _; rfl
      rw [hcomm, hn]; rfl
    | up sc j =>
      simp only [Control.succ]
      have hcomm : (succ p L g (Control.erase ⟨.up sc j, v, k⟩).scheduler e).map
          (Option.map Control.erase) =
          (succ p L g ⟨.up sc j, v, k⟩ e).map (Option.map Control.erase) := by
        dsimp only [Control.erase, Control.D.scheduler, Control.V.scheduler, succ]
        cases e.kind <;> try rfl
        apply word32_erase; intro _; fin_cases j <;> rfl
      rw [hcomm, hn]; rfl
    | total sc =>
      simp only [Control.succ]
      have hcomm : (succ p L g (Control.erase ⟨.total sc, v, k⟩).scheduler e).map
          (Option.map Control.erase) =
          (succ p L g ⟨.total sc, v, k⟩ e).map (Option.map Control.erase) := by
        dsimp only [Control.erase, Control.D.scheduler, Control.V.scheduler, succ]
        cases e.kind <;> try rfl
        apply word32_erase; intro x
        have h := erase_afterTotal (p := p) (L := L) (g := g) (k := sc)
          (d := ⟨.total sc, v, k⟩) (x := x)
        dsimp only [Control.erase, Control.D.scheduler, Control.V.scheduler] at h
        exact h.symm
      rw [hcomm, hn]; rfl
    | vote late =>
      simp only [Control.succ]
      have hcomm : (succ p L g (Control.erase ⟨.vote late, v, k⟩).scheduler e).map
          (Option.map Control.erase) =
          (succ p L g ⟨.vote late, v, k⟩ e).map (Option.map Control.erase) := by
        dsimp only [Control.erase, Control.D.scheduler, Control.V.scheduler, succ]
        cases e.kind <;> try rfl
        simp only [Option.map_some, erase_ite]
        split_ifs <;> rfl
      rw [hcomm, hn]; rfl
    | pre late =>
      simp only [Control.succ]
      have hcomm : (succ p L g (Control.erase ⟨.pre late, v, k⟩).scheduler e).map
          (Option.map Control.erase) =
          (succ p L g ⟨.pre late, v, k⟩ e).map (Option.map Control.erase) := by
        dsimp only [Control.erase, Control.D.scheduler, Control.V.scheduler, succ]
        cases e.kind <;> try rfl
        apply word32_erase; intro _; cases late <;> rfl
      rw [hcomm, hn]; rfl
    | tiles late =>
      simp only [Control.succ]
      rw [erase_tiles, hn]; rfl
    | q0 =>
      simp only [Control.succ]
      have hcomm : (succ p L g (Control.erase ⟨.q0, v, k⟩).scheduler e).map
          (Option.map Control.erase) =
          (succ p L g ⟨.q0, v, k⟩ e).map (Option.map Control.erase) := by
        dsimp only [Control.erase, Control.D.scheduler, Control.V.scheduler, succ]
        cases e.kind <;> try rfl
        rename_i a bs; dsimp only; cases rebuild 3 bs <;> try rfl
        dsimp only; apply word32_erase; intro _; rfl
      rw [hcomm, hn]; rfl
    | q1 =>
      simp only [Control.succ]
      have hcomm : (succ p L g (Control.erase ⟨.q1, v, k⟩).scheduler e).map
          (Option.map Control.erase) =
          (succ p L g ⟨.q1, v, k⟩ e).map (Option.map Control.erase) := by
        dsimp only [Control.erase, Control.D.scheduler, Control.V.scheduler, succ]
        cases e.kind <;> try rfl
        rename_i a bs; dsimp only; cases rebuild 3 bs <;> try rfl
        dsimp only; apply word32_erase; intro _; rfl
      rw [hcomm, hn]; rfl
    | uk =>
      simp only [Control.succ]
      have hcomm : (succ p L g (Control.erase ⟨.uk, v, k⟩).scheduler e).map
          (Option.map Control.erase) =
          (succ p L g ⟨.uk, v, k⟩ e).map (Option.map Control.erase) := by
        dsimp only [Control.erase, Control.D.scheduler, Control.V.scheduler, succ]
        cases e.kind <;> try rfl
        rename_i a bs; dsimp only; cases rebuild 3 bs <;> try rfl
        dsimp only; apply word32_erase; intro _; rfl
      rw [hcomm, hn]; rfl
    | rvote st =>
      simp only [Control.succ]
      have hcomm : (succ p L g (Control.erase ⟨.rvote st, v, k⟩).scheduler e).map
          (Option.map Control.erase) =
          (succ p L g ⟨.rvote st, v, k⟩ e).map (Option.map Control.erase) := by
        dsimp only [succ]
        cases e.kind <;> try rfl
        exact congrArg (some ∘ some) (erase_afterVote (d := ⟨.rvote st, v, k⟩)).symm
      rw [hcomm, hn]; rfl
    | rldw st c =>
      simp only [Control.succ]
      have hcomm : (succ p L g (Control.erase ⟨.rldw st c, v, k⟩).scheduler e).map
          (Option.map Control.erase) =
          (succ p L g ⟨.rldw st c, v, k⟩ e).map (Option.map Control.erase) := by
        dsimp only [Control.erase, Control.D.scheduler, Control.V.scheduler, succ]
        split_ifs <;> rfl
      rw [hcomm, hn]; rfl
    | rst st c =>
      simp only [Control.succ]
      have hcomm : (succ p L g (Control.erase ⟨.rst st c, v, k⟩).scheduler e).map
          (Option.map Control.erase) =
          (succ p L g ⟨.rst st c, v, k⟩ e).map (Option.map Control.erase) := by
        dsimp only [Control.erase, Control.D.scheduler, Control.V.scheduler, succ]
        split_ifs <;> rfl
      rw [hcomm, hn]; rfl
    | fw st m =>
      simp only [Control.succ]
      have hcomm : (succ p L g (Control.erase ⟨.fw st m, v, k⟩).scheduler e).map
          (Option.map Control.erase) =
          (succ p L g ⟨.fw st m, v, k⟩ e).map (Option.map Control.erase) := by
        dsimp only [Control.erase, Control.D.scheduler, Control.V.scheduler, succ]
        cases e.kind <;> try rfl
        rename_i l par ok acq sc; cases ok <;> rfl
      rw [hcomm, hn]; rfl
    | fst st j h =>
      simp only [Control.succ]
      have hcomm : (succ p L g (Control.erase ⟨.fst st j h, v, k⟩).scheduler e).map
          (Option.map Control.erase) =
          (succ p L g ⟨.fst st j h, v, k⟩ e).map (Option.map Control.erase) := by
        dsimp only [Control.erase, Control.D.scheduler, Control.V.scheduler, succ]
        split_ifs <;> rfl
      rw [hcomm, hn]; rfl
    | wend late =>
      simp only [Control.succ]
      have hcomm : (succ p L g (Control.erase ⟨.wend late, v, k⟩).scheduler e).map
          (Option.map Control.erase) =
          (succ p L g ⟨.wend late, v, k⟩ e).map (Option.map Control.erase) := by
        dsimp only [Control.erase, Control.D.scheduler, Control.V.scheduler, succ]
        cases e.kind <;> try rfl
        rename_i l par ok acq sc; cases ok <;> rfl
      rw [hcomm, hn]; rfl

/-! ### Event-shape tables (`Ev` and `Control.Ev`) and ledger classifier (`cls`) -/

/-- The shared offset of the barrier an arrival site signals. -/
@[expose] def arrOff : Site → Nat
  | .arr 0 => 96
  | .arr 1 => 104
  | .free => 192
  | .rarr 0 0 => 96
  | .rarr 0 1 => 200
  | .rarr 1 0 => 104
  | .rarr 1 1 => 192
  | .farr0 => 200
  | .farr 0 => 192
  | .farr 1 => 200
  | .fdone 0 0 => 96
  | .fdone 0 1 => 208
  | .fdone 1 0 => 104
  | .fdone 1 1 => 216
  | _ => 0

/-- The shared offset of the barrier a poll site polls, and its parity. -/
@[expose] def pollOff : Site → Nat
  | .fw 0 0 => 144
  | .fw 0 1 => 224
  | .fw 1 0 => 152
  | .fw 1 1 => 232
  | .wend _ => 232
  | _ => 0

@[expose] def pollPar : Site → Nat
  | .fw _ k => k.val
  | .wend l => if l then 0 else 1
  | _ => 0

/-- The lane's two named barriers with its softmax warp, and which one a site meets. -/
@[expose] def nbW (L : Launch) (g : Nat) : Fin 2 → BitVec 64
  | 0 => nb0W L g
  | 1 => nb1W L g

@[expose] def barK : Site → Fin 2
  | .nb k => k
  | .rbar st => st
  | .fbar st => st
  | _ => 0

/-- A ballot's predicate: the lane's prefix of work is at most the CTA index. -/
@[expose] def votePredR (p : Params) (L : Launch) (g : Nat) (c : SchedD) : Bool :=
  scmp .le .s (mad32 (prefixD L g c) (headsW p) (sub32 c.cur (mul32 c.tot (headsW p))))
    (ctaW L g)

/-- A read of a word, or undefined behaviour. -/
abbrev rdOrUb (e : Event) : Prop := (∃ a bs, e.kind = .rd a bs) ∨ ∃ f, e.kind = .ub f

/-- The event-shape table of the correction data machine. -/
@[expose] def Ev (p : Params) (L : Launch) (g : Nat) (d : D) (e : Event) : Prop :=
  match d.site with
  | .setmax => ∃ inc n inst, e.kind = .setMaxReg inc n inst
  | .bar1 => e.kind = .bar 2 (some 416) .sync
  | .barEnd _ => e.kind = .bar 2 (some 416) .arrive ∨ ∃ f, e.kind = .ub f
  | .nb _ | .rbar _ | .fbar _ => e.kind = .bar (nbW L g (barK d.site)).toNat (some 64) .sync
  | .arr _ | .free | .rarr _ _ | .farr0 | .farr _ | .fdone _ _ =>
    e.kind = .arrive (bl L g (arrOff d.site)) 0 1 true .cta
  | .fw _ _ | .wend _ =>
    ∃ ok, e.kind = .wait (bl L g (pollOff d.site)) (pollPar d.site) ok true .cta
  | .word _ | .q0 | .q1 | .uk | .rscale _ | .fsum _ | .fmax _ => rdOrUb e
  | .vote _ => ∃ b, e.kind = .vote (2 ^ 32 - 1) (votePredR p L g d.v.sc) b
  | .down _ => ∃ recv ok, e.kind = .shfl .down (.bits 32 d.v.sc.w) 1 31 recv ok
  | .up _ j => ∃ recv ok,
    e.kind = .shfl .up (.bits 32 (partialAt L g d.v.sc j)) (2 ^ j.val) 0 recv ok
  | .total _ => ∃ recv ok, e.kind = .shfl .idx (.bits 32 (prefixD L g d.v.sc)) 31 31 recv ok
  | .pre _ => ∃ recv ok,
    e.kind = .shfl .idx (.bits 32 (prefixD L g d.v.sc))
      (truncBits 32 (addi (popc d.v.sc.bal) (-1))).toNat 31 recv ok
  | .tiles _ => ∃ recv ok,
    e.kind = .shfl .idx (.bits 32 d.v.sc.tl) (truncBits 32 (popc d.v.sc.bal)).toNat 31 recv ok
  | .rvote st => ∃ b, e.kind = .vote (2 ^ 32 - 1)
    (Assumption.erealCompare .lt ((sOf d.v st).real : EReal) (1 : ℝ)) b
  | .rld _ _ | .fld _ _ => (∃ a vals sh, e.kind = .tc (.ld a vals sh)) ∨ ∃ f, e.kind = .ub f
  | .rldw _ _ => e.kind = .tc .waitLd ∨ (∃ a vals sh, e.kind = .tc (.ld a vals sh)) ∨
    ∃ f, e.kind = .ub f
  | .fwl _ _ => e.kind = .tc .waitLd
  | .rst _ _ => (∃ a vals sh, e.kind = .tc (.st a vals sh)) ∨ ∃ f, e.kind = .ub f
  | .rwait _ => e.kind = .tc .waitSt ∨ ∃ f, e.kind = .ub f
  | .fst _ _ _ | .lse _ => (∃ a bs, e.kind = .wr a bs) ∨ ∃ f, e.kind = .ub f
  | .fence _ => ∃ k sc, e.kind = .fenceProxy k sc
  | .exit _ => e.kind = .exit

/-- The event-shape table of the correction control machine. -/
@[expose] def Control.Ev (p : Params) (L : Launch) (g : Nat) (d : Control.D) (e : Event) : Prop :=
  match d.site with
  | .rvote _ => ∃ pred b, e.kind = .vote (2 ^ 32 - 1) pred b
  | _ => Correction.Ev p L g d.scheduler e

theorem Control.Ev.of_data {p : Params} {L : Launch} {g : Nat} {d : Correction.D} {e : Event}
    (h : Correction.Ev p L g d e) : Control.Ev p L g (Control.erase d) e := by
  obtain ⟨s, v, k⟩ := d
  cases s with
  | rvote st => obtain ⟨b, he⟩ := h; exact ⟨_, b, he⟩
  | _ => exact h

/-- The classes of an event of lane `g` for the correction ledger `Cnt`. -/
@[expose] def cls (L : Launch) (g : Nat) : Cnt → Event → Bool
  | .arrive o, e => match e.kind with | .arrive m _ _ _ _ => decide (m = bl L g o) | _ => false
  | .acquire o, e =>
    match e.kind with | .wait m _ true _ _ => decide (m = bl L g o) | _ => false
  | .bar2, e => match e.kind with | .bar i _ _ => decide (i = 2) | _ => false
  | .nb k, e => match e.kind with | .bar i _ _ => decide (i = (nbW L g k).toNat) | _ => false
  | .st, e => match e.kind with | .wr _ _ => true | _ => false

end
end PTX.Kernels.TmlFa4Fwd.Proof.Correction

/-! ## Deferred steps whose only undefined behaviour is a local fault (`StepAtL`)

The correction control and data proofs reach undefined behaviour only by a fault of the local run
after the event (a straight span instruction whose local rule errs, a load whose bytes do not
rebuild). `StepAtL` is `StepAt` with that evidence (`FaultAt` at the landing) in place of `Good`'s
undefined-behaviour alternative; a strict landing at a non-local site excludes it
(`not_faultEnd`), so the step is strict (`StepAtL.stepFor`). -/

namespace PTX.V5.Step
open PTX PTX.V5.Core

variable {K : Kernel} {A : List Assumption} {L : Launch} {g : Nat}

/-- State `t` makes undefined behaviour as a faulted state or at a local or guard-failing
instruction (not at a site instruction's template). -/
@[expose] def FaultAt (K : Kernel) (A : List Assumption) (L : Launch) (g : Nat) (t : TState) :
    Prop :=
  (∃ f, out K A L g t = .ev (.ub f)) ∧
    (t.fault ≠ none ∨ ∃ ins, K.code[t.pc]? = some ins ∧
      (ins.op.isLocal = true ∨ guardHolds t ins.guard ≠ .ok true))

/-- The local run from `u` ends in a `FaultAt` state. -/
@[expose] def FaultEnd (K : Kernel) (A : List Assumption) (L : Launch) (g : Nat) (u : TState) :
    Prop :=
  ∃ t', Relation.ReflTransGen (Tau K A L g) u t' ∧ FaultAt K A L g t'

/-- A faulted state is a `FaultAt` state. -/
theorem faultAt_of_fault {t : TState} {f : Fault} (hf : t.fault = some f) : FaultAt K A L g t :=
  ⟨⟨f, by simp [out, hf]⟩, .inl (by simp [hf])⟩

/-- `FaultEnd` extends backwards along local steps. -/
theorem FaultEnd.of_rtg {u t : TState} (hr : Relation.ReflTransGen (Tau K A L g) u t)
    (h : FaultEnd K A L g t) : FaultEnd K A L g u :=
  let ⟨t', hr', hf⟩ := h
  ⟨t', hr.trans hr', hf⟩

/-- A local run that reaches an unfaulted site instruction whose guard holds does not end in a
local fault. -/
theorem not_faultEnd {u t : TState} {ins : Instr} (hr : Relation.ReflTransGen (Tau K A L g) u t)
    (hf : t.fault = none) (hc : K.code[t.pc]? = some ins) (hl : ins.op.isLocal = false)
    (hg : guardHolds t ins.guard = .ok true) : ¬ FaultEnd K A L g u := by
  rintro ⟨t', hr', ⟨f, ho⟩, hd⟩
  have ho2 := out_event (K := K) (A := A) (L := L) (g := g) hf hc hg hl
  obtain rfl := stop_unique hr' hr ⟨_, ho⟩ ⟨_, ho2⟩
  rcases hd with hd | ⟨ins', hc', hd⟩
  · exact hd hf
  · rw [hc] at hc'
    cases hc'
    rcases hd with hd | hd
    · rw [hl] at hd; cases hd
    · exact hd hg

/-- A landing of a `.deferred` machine: a concrete state of the successor, or a local fault. -/
@[expose] def GoodF (C : SiteMachine .deferred K A L g) (d' : C.D) (t' : TState) : Prop :=
  (C.AtD d' t' ∧ C.inv d') ∨ FaultAt K A L g t'

theorem GoodF.good {C : SiteMachine .deferred K A L g} {d' : C.D} {t' : TState}
    (h : GoodF C d' t') : C.Good (some d') t' := by
  rcases h with h | ⟨h, -⟩
  · exact .inl h
  · exact .inr h

/-- **The step obligation with local-fault evidence**: `StepAt` of a `.deferred` machine whose
landings are `GoodF`. -/
structure StepAtL (C : SiteMachine .deferred K A L g) (d : C.D) : Prop where
  site : C.inv d → ∃ ins, K.code[C.pc d]? = some ins ∧ ins.op.isLocal = false ∧
    C.guardOk d ins.guard
  step : ∀ {t e u} ins, C.AtD d t → C.inv d → K.code[C.pc d]? = some ins →
    Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) →
    (C.next d e = some none ∨
      ∃ d' t', C.next d e = some (some d') ∧ Relation.ReflTransGen (Tau K A L g) u t' ∧
        GoodF C d' t') ∨
    (C.next d e = none ∧ Core.Machine.Dead (K := K) (A := A) (L := L) (g := g) u)

/-- `StepAtL` gives the deferred step obligation. -/
theorem StepAtL.stepAt {C : SiteMachine .deferred K A L g} {d : C.D} (h : StepAtL C d) :
    C.StepAt d where
  site := h.site
  step ins ha hi hc hf := by
    rcases h.step ins ha hi hc hf with (h1 | ⟨d', t', hn, hr, hg⟩) | h4
    · exact .inl (.inl h1)
    · exact .inl (.inr ⟨d', t', hn, hr, hg.good⟩)
    · exact .inr h4

/-- **Strictness from local-fault freedom**: a `StepAtL` step is strict for an event whose
continuing post-states run, unfaulted, to a non-local site instruction whose guard holds. -/
theorem StepAtL.stepFor {C : SiteMachine .deferred K A L g} {d : C.D} {e : Event}
    (h : StepAtL C d)
    (hl : ∀ {t u : TState} (ins : Instr), C.AtD d t → C.inv d → K.code[C.pc d]? = some ins →
      Fires (C.pc d) (eventTmpl A L g t ins.op) e (some u) →
      (∃ d', C.next d e = some (some d')) →
      ∃ t' ins', Relation.ReflTransGen (Tau K A L g) u t' ∧ t'.fault = none ∧
        K.code[t'.pc]? = some ins' ∧ ins'.op.isLocal = false ∧
        guardHolds t' ins'.guard = .ok true) :
    C.StepFor d e := by
  intro t u ins ha hi hc hf
  rcases h.step ins ha hi hc hf with (h1 | ⟨d', t', hn, hr, hg⟩) | h4
  · exact .inl (.inl h1)
  · rcases hg with hg | hfa
    · exact .inl (.inr ⟨d', t', hn, hr, hg.1, hg.2⟩)
    · exfalso
      obtain ⟨t2, ins', hr2, hf2, hc2, hl2, hg2⟩ := hl ins ha hi hc hf ⟨d', hn⟩
      exact not_faultEnd hr2 hf2 hc2 hl2 hg2 ⟨t', hr, hfa⟩
  · exact .inr h4

end PTX.V5.Step

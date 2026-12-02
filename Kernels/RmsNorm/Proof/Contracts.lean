-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.RmsNorm.Spec
public import Kernels.RmsNorm.Assumptions
public import Kernels.RmsNorm.Proof.Math
public import Lemmas.Kernel.Goals
public import Kernels.RmsNorm.Proof.Ref.FloatOutcome
public import Lemmas.Hw.CtaBarrier.CtaBarrierIdSourceCount
public import Lemmas.Exec.Execution.NoBarArrive
public import Lemmas.Exec.Execution.NoTma

@[expose] public section

/-! # Pure-PCC v5.3 contracts for `rmsnorm`

State-free, PC-free, register-free, AST-free interface between the thread refinement layer (`Ref/`)
and all upper layers (`Protocol/`, `Progress/`, `Safety/`, `Result/`, `Accesses`, `Arrivals`,
`Bound`, `NoStop`, `Readings`, `Reduce`, `Values`). -/

namespace PTX.Kernels.RmsNorm.Proof
open PTX PTX.Proof PTX.V5 PTX.V5.Core
open PTX.V5.Domain (cvtPairE cvtPairV cvtPairV_bytes)

noncomputable section

local notation "Prod" => [Assumptions.idealArith, Assumptions.exactApprox]

/-! ### Abstract sites and PC table -/

/-- The event sites of a thread. -/
inductive Site where
  /-- The shuffle of the warp index. -/
  | shfl0
  /-- The input loads of the two tiles and the stores of the converted inputs. -/
  | ldxa | stxa0 | stxa1 | ldxb | stxb0 | stxb1
  /-- Round `k` of the warp's butterfly. -/
  | bfa (k : Nat)
  /-- Lane 0's store of its warp's sum. -/
  | stws
  /-- The first barrier. -/
  | bar0
  /-- Lanes 0..7 of warp 0: the load of a warp sum. -/
  | ldws
  /-- Round `k` of warp 0's butterfly over the warp sums. -/
  | bfb (k : Nat)
  /-- Thread 0's store of the total. -/
  | stts
  /-- The second barrier. -/
  | bar1
  /-- The load of the total. -/
  | ldts
  /-- Tile 0: the weights, the reloaded inputs, the outputs. -/
  | ldwa | ldsa0 | ldsa1 | stoa
  /-- Tile 1: the weights, the reloaded inputs, the outputs. -/
  | ldwb | ldsb0 | ldsb1 | stob
  /-- The third barrier, ending the row. -/
  | bar2
  | exit
  deriving DecidableEq

/-- Abstract PC table for the 33 event sites, instantiated from `Cert/` in `Ref/`. -/
structure SitePcs where
  shfl0 : Nat
  ldxa : Nat
  stxa0 : Nat
  stxa1 : Nat
  ldxb : Nat
  stxb0 : Nat
  stxb1 : Nat
  bfa0 : Nat
  bfa1 : Nat
  bfa2 : Nat
  bfa3 : Nat
  bfa4 : Nat
  stws : Nat
  bar0 : Nat
  ldws : Nat
  bfb0 : Nat
  bfb1 : Nat
  bfb2 : Nat
  bfb3 : Nat
  bfb4 : Nat
  stts : Nat
  bar1 : Nat
  ldts : Nat
  ldwa : Nat
  ldsa0 : Nat
  ldsa1 : Nat
  stoa : Nat
  ldwb : Nat
  ldsb0 : Nat
  ldsb1 : Nat
  stob : Nat
  bar2 : Nat
  exit : Nat

def SitePcs.pc (Pcs : SitePcs) : Site → Nat
  | .shfl0 => Pcs.shfl0 | .ldxa => Pcs.ldxa | .stxa0 => Pcs.stxa0
  | .stxa1 => Pcs.stxa1 | .ldxb => Pcs.ldxb | .stxb0 => Pcs.stxb0
  | .stxb1 => Pcs.stxb1
  | .bfa 0 => Pcs.bfa0 | .bfa 1 => Pcs.bfa1 | .bfa 2 => Pcs.bfa2
  | .bfa 3 => Pcs.bfa3 | .bfa _ => Pcs.bfa4
  | .stws => Pcs.stws | .bar0 => Pcs.bar0 | .ldws => Pcs.ldws
  | .bfb 0 => Pcs.bfb0 | .bfb 1 => Pcs.bfb1 | .bfb 2 => Pcs.bfb2
  | .bfb 3 => Pcs.bfb3 | .bfb _ => Pcs.bfb4
  | .stts => Pcs.stts | .bar1 => Pcs.bar1 | .ldts => Pcs.ldts
  | .ldwa => Pcs.ldwa | .ldsa0 => Pcs.ldsa0 | .ldsa1 => Pcs.ldsa1
  | .stoa => Pcs.stoa | .ldwb => Pcs.ldwb | .ldsb0 => Pcs.ldsb0
  | .ldsb1 => Pcs.ldsb1 | .stob => Pcs.stob | .bar2 => Pcs.bar2
  | .exit => Pcs.exit

/-- The sites of four-element vector accesses. -/
def Site.vec : Site → Bool
  | .ldxa | .stxa0 | .stxa1 | .ldxb | .stxb0 | .stxb1 | .ldwa | .ldsa0 | .ldsa1 | .stoa
  | .ldwb | .ldsb0 | .ldsb1 | .stob => true
  | _ => false

/-- The sites of four-element vector loads. -/
def Site.vload : Site → Bool
  | .ldxa | .ldxb | .ldwa | .ldsa0 | .ldsa1 | .ldwb | .ldsb0 | .ldsb1 => true
  | _ => false

/-- The sites inside a row iteration. -/
def Site.inRow : Site → Bool
  | .shfl0 | .exit => false
  | _ => true

/-- Abstract state of a thread before an event. -/
structure D where
  site : Site
  /-- The element of a vector access. -/
  sub : Nat := 0
  /-- The values a vector load has read so far. -/
  acc : List Value := []
  /-- The row iteration. -/
  i : Nat := 0
  /-- Raw values of a vector load not yet consumed: the inputs or the weights. -/
  raw : List Value := []
  /-- The raw values of the two reloads of the staged inputs. -/
  rs0 : List Value := []
  rs1 : List Value := []
  /-- The words of the inputs of the two tiles. -/
  xa : List Value := []
  xb : List Value := []
  /-- The values received in the warp's butterfly. -/
  ra : Nat → Value := fun _ => b32 0
  /-- Warp 0's loaded warp sum (`0` for lanes 8..31). -/
  u : Value := b32 0
  /-- The values received in warp 0's butterfly. -/
  rb : Nat → Value := fun _ => b32 0
  /-- The loaded total. -/
  tt : Value := b32 0

/-! ### Row geometry and outcomes of the code -/

/-- The row of iteration `i`. -/
abbrev row (g i : Nat) : Nat := g / 256 + 152 * i

/-- The byte offset of the thread's tile-0 elements in a row-major `Bt × 4096` half array. -/
abbrev off (g i : Nat) : Nat := 2 * (4096 * row g i + 8 * (g % 256))

/-- Element `j` of a 16-byte vector access at `a`. -/
def vacc (sp : Space) (c a j : Nat) : Acc :=
  { loc := ⟨sp, c, a + 4 * j⟩, size := 4, elem := j }

/-- The lane offset of butterfly round `k`. -/
def bfOff : Nat → Nat
  | 0 => 16 | 1 => 8 | 2 => 4 | 3 => 2 | _ => 1

/-- `add.ftz.f32 d, a, b`, whose value is the outcome of the ideal sum. -/
def addV (x y : Value) : Value := okVal (b32 0) (floatE (addI true) [x, y])

/-- `fma.rn.ftz.f32 d, x, x, z`: the square of `x` added to `z`. -/
def fmaV (x z : Value) : Value := okVal (b32 0) (floatE (fmaI .rn true) [x, x, z])

/-- `mul.rz.ftz.f32x2 d, w, c`: the pair of products. -/
def mulV (w c : Value) : Value := okVal (.pair (b32 0) (b32 0)) (floatE (mul2I .rz true) [w, c])

/-- Half `k` of four words: the low half of word `k / 2` for even `k`, else its high half. -/
def halfOf (ws : List Value) (k : Nat) : Value :=
  if k % 2 = 0 then (splitValue 32 (ws.getD (k / 2) (b32 0))).1
  else (splitValue 32 (ws.getD (k / 2) (b32 0))).2

/-- Half `k` of four words widened to single precision (`cvt.f32.f16`). -/
def xw (ws : List Value) (k : Nat) : Value := okVal (b32 0) (widenE (halfOf ws k))

/-- The `0f00000000` operand of the first fused multiply-add. -/
abbrev z0 : Value := b32 0

/-- The chain of fused multiply-adds of the squares of the first `n` widened halves of `ws` onto
`z`. -/
def fmaRun (ws : List Value) : Nat → Value → Value
  | 0, z => z
  | n + 1, z => fmaV (xw ws n) (fmaRun ws n z)

/-- The sum of squares of the thread's sixteen inputs, as computed. -/
def ssqV (d : D) : Value := fmaRun d.xb 8 (fmaRun d.xa 8 z0)

/-- `q` after adding the first `k` received values `r 0, ..., r (k-1)`. -/
def bsumV (q : Value) (r : Nat → Value) : Nat → Value
  | 0 => q
  | k + 1 => addV (bsumV q r k) (r k)

/-- The operand of round `k` of warp 0's butterfly: the loaded warp sum, then the partial sums. -/
def bfbOp (d : D) (k : Nat) : Value := bsumV d.u d.rb k

/-- The `f32` constant `0f45800000` (`4096`), moved to a register. -/
abbrev c4096w : Value := b32 1166016512

/-- The `f32` constant `0f358637BD` (`eps`). -/
abbrev epsw : Value := b32 897988541

/-- `div.approx.ftz.f32` of a total by `4096`. -/
def divV (T : Value) : Value := okVal (b32 0) (approxE (divI true) [T, c4096w])

/-- The scale factor of a total: `rsqrt.approx.ftz.f32` of the mean plus `eps`. -/
def rrV (T : Value) : Value := okVal (b32 0) (approxE (rsqrtI true) [addV (divV T) epsw])

/-- The pair of scale factors (`mov.b64 d, {r, r}`). -/
def cpair (T : Value) : Value := joinValue (rrV T) (rrV T)

/-- Pair `j` of the reloaded inputs (`mov.b64 d, {a, b}`): the first two from `r0`, the last two
from `r1`. -/
def pw (r0 r1 : List Value) (j : Nat) : Value :=
  match j with
  | 0 => joinValue (r0.getD 0 (b32 0)) (r0.getD 1 (b32 0))
  | 1 => joinValue (r0.getD 2 (b32 0)) (r0.getD 3 (b32 0))
  | 2 => joinValue (r1.getD 0 (b32 0)) (r1.getD 1 (b32 0))
  | _ => joinValue (r1.getD 2 (b32 0)) (r1.getD 3 (b32 0))

/-- Pair `j` of the reloaded inputs times the scale factors, and its two lanes. -/
def mm1 (r0 r1 : List Value) (c : Value) (j : Nat) : Value := mulV (pw r0 r1 j) c
def ml1 (r0 r1 : List Value) (c : Value) (j : Nat) : Value := (splitValue 64 (mm1 r0 r1 c j)).1
def mh1 (r0 r1 : List Value) (c : Value) (j : Nat) : Value := (splitValue 64 (mm1 r0 r1 c j)).2

/-- Those lanes times the pair `j` of widened weights `w`, and its two lanes. -/
def mm2 (w r0 r1 : List Value) (c : Value) (j : Nat) : Value :=
  mulV (joinValue (ml1 r0 r1 c j) (mh1 r0 r1 c j)) (joinValue (xw w (2 * j)) (xw w (2 * j + 1)))
def ml2 (w r0 r1 : List Value) (c : Value) (j : Nat) : Value := (splitValue 64 (mm2 w r0 r1 c j)).1
def mh2 (w r0 r1 : List Value) (c : Value) (j : Nat) : Value := (splitValue 64 (mm2 w r0 r1 c j)).2

/-- Output pair `j` of a tile: the two products converted to halves (`cvt.rn.f16x2.f32`). -/
def outV (w r0 r1 : List Value) (c : Value) (j : Nat) : Value :=
  cvtPairV (mh2 w r0 r1 c j) (ml2 w r0 r1 c j)

/-- The `f32` literal `0f45800000` as a real (`4096`). -/
def c4096 : ℝ := (((f32Value 1166016512).getD 0 : ℚ) : ℝ)

/-- The scale factor `1 / sqrt(total / 4096 + eps)` of a total. -/
def rms (tt : ℝ) : ℝ := 1 / Real.sqrt (tt / c4096 + eps)

/-! ### Widths and literal values of outcomes -/

theorem addV_bytes (x y : Value) : (addV x y).bytes = 4 := okVal_bytes (floatE_add_four _ _)
theorem fmaV_bytes (x z : Value) : (fmaV x z).bytes = 4 := okVal_bytes (floatE_fma_four _ _ _)
theorem xw_bytes (ws : List Value) (k : Nat) : (xw ws k).bytes = 4 := okVal_bytes (widenE_four _)
theorem divV_bytes (T : Value) : (divV T).bytes = 4 := okVal_bytes (approxE_four rfl _)
theorem rrV_bytes (T : Value) : (rrV T).bytes = 4 := okVal_bytes (approxE_four rfl _)

theorem fmaRun_bytes (ws : List Value) {z : Value} (hz : z.bytes = 4) :
    ∀ n, (fmaRun ws n z).bytes = 4
  | 0 => hz
  | _ + 1 => fmaV_bytes _ _

theorem ssqV_bytes (d : D) : (ssqV d).bytes = 4 := fmaRun_bytes _ (fmaRun_bytes _ rfl 8) 8

theorem bsumV_bytes {q : Value} (hq : q.bytes = 4) (r : Nat → Value) :
    ∀ k, (bsumV q r k).bytes = 4
  | 0 => hq
  | _ + 1 => addV_bytes _ _

theorem mulV_pair (w c : Value) :
    ∃ a b, mulV w c = .pair a b ∧ a.bytes = 4 ∧ b.bytes = 4 := okVal_pair (floatE_mul2_pair4 _ _ _)

theorem outV_bytes (w r0 r1 : List Value) (c : Value) (j : Nat) : (outV w r0 r1 c j).bytes = 4 :=
  cvtPairV_bytes _ _

theorem mulV_lanes (w c : Value) : (splitValue 64 (mulV w c)).1.bytes = 4 ∧
    (splitValue 64 (mulV w c)).2.bytes = 4 := by
  obtain ⟨a, b, h, ha, hb⟩ := mulV_pair w c
  rw [h]; exact ⟨ha, hb⟩

/-- A packed product unpacks into its two lanes. -/
theorem unpackE_mulV (w c : Value) :
    (unpackE 64 (mulV w c)).toBool = true := by
  obtain ⟨a, b, h, ha, hb⟩ := mulV_pair w c
  rw [h, unpackE_pair ha hb]; rfl

theorem ml1_bytes (r0 r1 : List Value) (c : Value) (j : Nat) : (ml1 r0 r1 c j).bytes = 4 :=
  (mulV_lanes _ _).1
theorem mh1_bytes (r0 r1 : List Value) (c : Value) (j : Nat) : (mh1 r0 r1 c j).bytes = 4 :=
  (mulV_lanes _ _).2
theorem ml2_bytes (w r0 r1 : List Value) (c : Value) (j : Nat) : (ml2 w r0 r1 c j).bytes = 4 :=
  (mulV_lanes _ _).1
theorem mh2_bytes (w r0 r1 : List Value) (c : Value) (j : Nat) : (mh2 w r0 r1 c j).bytes = 4 :=
  (mulV_lanes _ _).2

theorem f32Value_4096 : f32Value 1166016512 = some 4096 := by
  simp [f32Value, FloatFmt.decode, FloatFmt.layout, Layout.decode, Layout.fieldVal,
    Layout.magnitude, Layout.bias, Layout.width, FVal.num]
  norm_num

theorem c4096_eq : c4096 = 4096 := by norm_num [c4096, f32Value_4096]

theorem valFloat_4096 : valFloat .f32 (b32 1166016512) = .ok c4096 := by
  rw [valFloat_b32 f32Value_4096 (by norm_num), c4096_eq]; norm_num

theorem f32Value_eps : f32Value 897988541 = some ((f32Value 897988541).getD 0) := by
  simp [f32Value, FloatFmt.decode, FloatFmt.layout, Layout.decode, Layout.fieldVal,
    Layout.magnitude, Layout.bias, Layout.width, FVal.num]

theorem valFloat_eps : valFloat .f32 (.bits 32 (BitVec.ofNat 64 897988541)) = .ok eps :=
  valFloat_b32 f32Value_eps (by norm_num)

/-! ### Abstract transitions and invariant -/

/-- An element of a vector load: the element's bytes rebuild to a value, kept in `acc`; after the
last element `k` continues with the four values, or stops. Bytes that do not rebuild fault. -/
def loadNext (d : D) (e : Event) (k : List Value → Option D) : Option (Option D) :=
  match e.kind with
  | .rd _ bs => match rebuild 3 bs with
    | .ok v =>
      if d.sub + 1 < 4 then some (some { d with sub := d.sub + 1, acc := d.acc ++ [v] })
      else (k (d.acc ++ [v])).map some
    | .error _ => none
  | _ => none

/-- An element of a vector store; after the last element the thread continues at `d'`. -/
def storeNext (d d' : D) : Option (Option D) :=
  if d.sub + 1 < 4 then some (some { d with sub := d.sub + 1 }) else some (some d')

/-- The words `ws` of a tile unpack into halves that widen, and the fused multiply-adds of the
squares onto `z` do not fault: the input loads' code (`unpackE`, `widenE`, `floatE`). -/
def xOk (ws : List Value) (z : Value) : Bool :=
    (unpackE 32 (ws.getD 0 (b32 0))).toBool && (widenE (halfOf ws 0)).toBool &&
      (widenE (halfOf ws 1)).toBool &&
    (unpackE 32 (ws.getD 1 (b32 0))).toBool && (widenE (halfOf ws 2)).toBool &&
      (widenE (halfOf ws 3)).toBool &&
    (unpackE 32 (ws.getD 2 (b32 0))).toBool && (widenE (halfOf ws 4)).toBool &&
      (widenE (halfOf ws 5)).toBool &&
    (unpackE 32 (ws.getD 3 (b32 0))).toBool && (widenE (halfOf ws 6)).toBool &&
      (widenE (halfOf ws 7)).toBool &&
    (floatE (fmaI .rn true) [xw ws 0, xw ws 0, fmaRun ws 0 z]).toBool &&
    (floatE (fmaI .rn true) [xw ws 1, xw ws 1, fmaRun ws 1 z]).toBool &&
    (floatE (fmaI .rn true) [xw ws 2, xw ws 2, fmaRun ws 2 z]).toBool &&
    (floatE (fmaI .rn true) [xw ws 3, xw ws 3, fmaRun ws 3 z]).toBool &&
    (floatE (fmaI .rn true) [xw ws 4, xw ws 4, fmaRun ws 4 z]).toBool &&
    (floatE (fmaI .rn true) [xw ws 5, xw ws 5, fmaRun ws 5 z]).toBool &&
    (floatE (fmaI .rn true) [xw ws 6, xw ws 6, fmaRun ws 6 z]).toBool &&
    (floatE (fmaI .rn true) [xw ws 7, xw ws 7, fmaRun ws 7 z]).toBool

/-- The weight words `w` unpack into halves that widen. -/
def tileW (w : List Value) : Bool :=
    (unpackE 32 (w.getD 0 (b32 0))).toBool && (widenE (halfOf w 0)).toBool &&
      (widenE (halfOf w 1)).toBool &&
    (unpackE 32 (w.getD 1 (b32 0))).toBool && (widenE (halfOf w 2)).toBool &&
      (widenE (halfOf w 3)).toBool &&
    (unpackE 32 (w.getD 2 (b32 0))).toBool && (widenE (halfOf w 4)).toBool &&
      (widenE (halfOf w 5)).toBool &&
    (unpackE 32 (w.getD 3 (b32 0))).toBool && (widenE (halfOf w 6)).toBool &&
      (widenE (halfOf w 7)).toBool

/-- The reloaded pairs `r0`, `r1` pack and multiply with the pair `c` of scale factors. -/
def tileP (r0 r1 : List Value) (c : Value) : Bool :=
    (packE (r0.getD 0 (b32 0)) (r0.getD 1 (b32 0))).toBool &&
    (floatE (mul2I .rz true) [pw r0 r1 0, c]).toBool &&
    (packE (r0.getD 2 (b32 0)) (r0.getD 3 (b32 0))).toBool &&
    (floatE (mul2I .rz true) [pw r0 r1 1, c]).toBool &&
    (packE (r1.getD 0 (b32 0)) (r1.getD 1 (b32 0))).toBool &&
    (floatE (mul2I .rz true) [pw r0 r1 2, c]).toBool &&
    (packE (r1.getD 2 (b32 0)) (r1.getD 3 (b32 0))).toBool &&
    (floatE (mul2I .rz true) [pw r0 r1 3, c]).toBool

/-- The products multiply with the pairs of widened weights. -/
def tileQ (w r0 r1 : List Value) (c : Value) : Bool :=
    (floatE (mul2I .rz true) [joinValue (ml1 r0 r1 c 0) (mh1 r0 r1 c 0),
      joinValue (xw w 0) (xw w 1)]).toBool &&
    (floatE (mul2I .rz true) [joinValue (ml1 r0 r1 c 1) (mh1 r0 r1 c 1),
      joinValue (xw w 2) (xw w 3)]).toBool &&
    (floatE (mul2I .rz true) [joinValue (ml1 r0 r1 c 2) (mh1 r0 r1 c 2),
      joinValue (xw w 4) (xw w 5)]).toBool &&
    (floatE (mul2I .rz true) [joinValue (ml1 r0 r1 c 3) (mh1 r0 r1 c 3),
      joinValue (xw w 6) (xw w 7)]).toBool

/-- The results convert to pairs of halves. -/
def tileC (w r0 r1 : List Value) (c : Value) : Bool :=
    (cvtPairE (mh2 w r0 r1 c 0) (ml2 w r0 r1 c 0)).toBool &&
    (cvtPairE (mh2 w r0 r1 c 1) (ml2 w r0 r1 c 1)).toBool &&
    (cvtPairE (mh2 w r0 r1 c 2) (ml2 w r0 r1 c 2)).toBool &&
    (cvtPairE (mh2 w r0 r1 c 3) (ml2 w r0 r1 c 3)).toBool

/-- The weight words `w` widen, the reloaded pairs `r0`, `r1` pack and multiply with the pair `c`
of scale factors, the products multiply with the weights, and the results convert to halves. -/
def tileOk (w r0 r1 : List Value) (c : Value) : Bool :=
  tileW w && tileP r0 r1 c && tileQ w r0 r1 c && tileC w r0 r1 c

/-- The total `T` divides by `4096`, adds `eps` and has an inverse square root. -/
def ttOk (T : Value) : Bool :=
  (approxE (divI true) [T, c4096w]).toBool && (floatE (addI true) [divV T, epsw]).toBool &&
    (approxE (rsqrtI true) [addV (divV T) epsw]).toBool

/-- The successor after a received butterfly value `y` in round `k`. -/
def bfaNext (g : Nat) (d : D) (k : Nat) (y : Value) : D :=
  let d' := { d with ra := Function.update d.ra k y }
  if k + 1 < 5 then { d' with site := .bfa (k + 1) }
  else if g % 256 % 32 = 0 then { d' with site := .stws } else { d' with site := .bar0 }

/-- The successor after warp 0's received value `y` in round `k`. -/
def bfbNext (g : Nat) (d : D) (k : Nat) (y : Value) : D :=
  let d' := { d with rb := Function.update d.rb k y }
  if k + 1 < 5 then { d' with site := .bfb (k + 1) }
  else if g % 256 = 0 then { d' with site := .stts } else { d' with site := .bar1 }

/-- The output stores of tile 0 after its second reload `vs`. -/
def tileA (d : D) (vs : List Value) : D :=
  { d with site := .stoa, sub := 0, acc := [], rs1 := vs }

/-- The output stores of tile 1 after its second reload `vs`. -/
def tileB (d : D) (vs : List Value) : D :=
  { d with site := .stob, sub := 0, acc := [], rs1 := vs }

def next (P : Params) (g : Nat) (d : D) (e : Event) : Option (Option D) :=
  match d.site with
  | .shfl0 =>
    if g / 256 < P.Bt then some (some { d with site := .ldxa, i := 0 })
    else some (some { d with site := .exit })
  | .ldxa => loadNext d e fun vs =>
      if xOk vs z0 then some { d with site := .stxa0, sub := 0, acc := [], xa := vs } else none
  | .stxa0 => storeNext d { d with site := .stxa1, sub := 0 }
  | .stxa1 => storeNext d { d with site := .ldxb, sub := 0 }
  | .ldxb => loadNext d e fun vs =>
      if xOk vs (fmaRun d.xa 8 z0) then
        some { d with site := .stxb0, sub := 0, acc := [], xb := vs }
      else none
  | .stxb0 => storeNext d { d with site := .stxb1, sub := 0 }
  | .stxb1 => storeNext d { d with site := .bfa 0, sub := 0 }
  | .bfa k =>
    match e.kind with
    | .shfl _ _ _ _ recv _ =>
      if (floatE (addI true) [bsumV (ssqV d) d.ra k, recv]).toBool then
        some (some (bfaNext g d k recv))
      else none
    | _ => none
  | .stws => some (some { d with site := .bar0 })
  | .bar0 =>
    if 31 < g % 256 then some (some { d with site := .bar1 })
    else if g % 256 < 8 then some (some { d with site := .ldws })
    else some (some { d with site := .bfb 0, u := b32 0 })
  | .ldws =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => if v.bytes = 4 then some (some { d with site := .bfb 0, u := v }) else none
      | .error _ => none
    | _ => none
  | .bfb k =>
    match e.kind with
    | .shfl _ _ _ _ recv _ =>
      if (floatE (addI true) [bsumV d.u d.rb k, recv]).toBool then
        some (some (bfbNext g d k recv))
      else none
    | _ => none
  | .stts => some (some { d with site := .bar1 })
  | .bar1 => some (some { d with site := .ldts })
  | .ldts =>
    match e.kind with
    | .rd _ bs => match rebuild 3 bs with
      | .ok v => if ttOk v then some (some { d with site := .ldwa, tt := v, raw := [] }) else none
      | .error _ => none
    | _ => none
  | .ldwa => loadNext d e fun vs => some { d with site := .ldsa0, sub := 0, acc := [], raw := vs }
  | .ldsa0 => loadNext d e fun vs => some { d with site := .ldsa1, sub := 0, acc := [], rs0 := vs }
  | .ldsa1 => loadNext d e fun vs =>
      if tileOk d.raw d.rs0 vs (cpair d.tt) then some (tileA d vs) else none
  | .stoa => storeNext d { d with site := .ldwb, sub := 0, raw := [] }
  | .ldwb => loadNext d e fun vs => some { d with site := .ldsb0, sub := 0, acc := [], raw := vs }
  | .ldsb0 => loadNext d e fun vs => some { d with site := .ldsb1, sub := 0, acc := [], rs0 := vs }
  | .ldsb1 => loadNext d e fun vs =>
      if tileOk d.raw d.rs0 vs (cpair d.tt) then some (tileB d vs) else none
  | .stob => storeNext d { d with site := .bar2, sub := 0 }
  | .bar2 =>
    if row g (d.i + 1) < P.Bt then some (some { d with site := .ldxa, i := d.i + 1 })
    else some (some { d with site := .exit, i := d.i + 1 })
  | .exit => none

/-- Abstract state invariant. -/
structure Inv (P : Params) (g : Nat) (d : D) : Prop where
  /-- A vector access is at one of its four elements, any other site at none. -/
  sub : (d.site.vec = true → d.sub < 4) ∧ (d.site.vec = false → d.sub = 0)
  /-- A vector load has read the elements before `sub`; no other site holds read values. -/
  acc : d.acc.length = if d.site.vload then d.sub else 0
  /-- A site of a row iteration is in a row of the batch; the exit is past the last row. -/
  row : d.site.inRow = true → row g d.i < P.Bt
  exit : d.site = .exit → P.Bt ≤ g / 256 + 152 * d.i
  /-- The butterfly rounds. -/
  bfa : ∀ k, d.site = .bfa k → k < 5
  bfb : ∀ k, d.site = .bfb k → k < 5 ∧ g % 256 < 32
  /-- The threads of warp 0's reduction. -/
  ldws : d.site = .ldws → g % 256 < 8
  stts : d.site = .stts → g % 256 = 0
  stws : d.site = .stws → g % 256 % 32 = 0
  /-- Warp 0's loaded value is an operand of the shuffle. -/
  u : d.site = .bfb 0 → d.u.bytes = 4
  /-- The raw values of the vector loads before the conversions. -/
  raw : (d.site = .ldsa0 ∨ d.site = .ldsb0 → d.raw.length = 4) ∧
    (d.site = .ldsa1 ∨ d.site = .ldsb1 → d.raw.length = 4 ∧ d.rs0.length = 4)

/-! ### Abstract trace state (`stateAt`) -/

def stepState (P : Params) (g : Nat) : Option (Option D) → Event → Option (Option D)
  | some (some d), e => next P g d e
  | σ, _ => σ

/-- The abstract state of thread `g` before its `k`-th event (purely from `next`). -/
def stateAt (P : Params) (X : Execution) (g k : Nat) : Option (Option D) :=
  ((X.tr g).take k).foldl (stepState P g) (some (some { site := .shfl0 }))

theorem stateAt_zero (P : Params) (X : Execution) (g : Nat) :
    stateAt P X g 0 = some (some { site := .shfl0 }) := rfl

theorem stateAt_succ {P : Params} {X : Execution} {g k : Nat} {e : Event}
    (h : X.get (g, k) = some e) :
    stateAt P X g (k + 1) = stepState P g (stateAt P X g k) e := by
  change (X.tr g)[k]? = some e at h
  simp only [stateAt, List.take_add_one, h, Option.toList_some, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-! ### Positions within a row -/

/-- `1` for lane 0 of a warp. -/
def l0 (g : Nat) : Nat := if g % 256 % 32 = 0 then 1 else 0
/-- `1` for the threads 0..7 of a CTA. -/
def l8 (g : Nat) : Nat := if g % 256 < 8 then 1 else 0
/-- `1` for warp 0 of a CTA. -/
def w0 (g : Nat) : Nat := if g % 256 < 32 then 1 else 0
/-- `1` for thread 0 of a CTA. -/
def t0 (g : Nat) : Nat := if g % 256 = 0 then 1 else 0

/-- The offset of the second barrier in a row. -/
def p1 (g : Nat) : Nat := 30 + l0 g + 5 * w0 g + l8 g + t0 g

/-- The number of events of a row. -/
def rowLen (g : Nat) : Nat := p1 g + 35

/-- The offset of a state's event within its row. -/
def D.pos (g : Nat) (d : D) : Nat :=
  match d.site with
  | .shfl0 | .exit => 0
  | .ldxa => d.sub | .stxa0 => 4 + d.sub | .stxa1 => 8 + d.sub | .ldxb => 12 + d.sub
  | .stxb0 => 16 + d.sub | .stxb1 => 20 + d.sub | .bfa k => 24 + k | .stws => 29
  | .bar0 => 29 + l0 g | .ldws => 30 + l0 g | .bfb k => 30 + l0 g + l8 g + k
  | .stts => 35 + l0 g + l8 g | .bar1 => p1 g | .ldts => p1 g + 1
  | .ldwa => p1 g + 2 + d.sub | .ldsa0 => p1 g + 6 + d.sub | .ldsa1 => p1 g + 10 + d.sub
  | .stoa => p1 g + 14 + d.sub | .ldwb => p1 g + 18 + d.sub | .ldsb0 => p1 g + 22 + d.sub
  | .ldsb1 => p1 g + 26 + d.sub | .stob => p1 g + 30 + d.sub | .bar2 => p1 g + 34

/-- The offset of the first element of a vector access within its row. -/
def D.vbase (g : Nat) (d : D) : Nat :=
  match d.site with
  | .ldxa => 0 | .stxa0 => 4 | .stxa1 => 8 | .ldxb => 12 | .stxb0 => 16 | .stxb1 => 20
  | .ldwa => p1 g + 2 | .ldsa0 => p1 g + 6 | .ldsa1 => p1 g + 10 | .stoa => p1 g + 14
  | .ldwb => p1 g + 18 | .ldsb0 => p1 g + 22 | .ldsb1 => p1 g + 26 | .stob => p1 g + 30
  | _ => 0

/-- The position of the first event of row iteration `i` in the trace. -/
def rowBase (g i : Nat) : Nat := 1 + rowLen g * i

/-- The position of a state's event in its thread's trace: the shuffle first, then the rows, and
the exit after the last row. -/
def D.idx (g : Nat) (d : D) : Nat :=
  match d.site with
  | .shfl0 => 0
  | .exit => rowBase g d.i
  | _ => rowBase g d.i + d.pos g

/-- The arrivals on barrier `0` before a state's event: two per completed row, then the first
and second barrier of the current row. -/
def D.bc0 (d : D) : Nat :=
  match d.site with
  | .shfl0 => 0
  | .ldxa | .stxa0 | .stxa1 | .ldxb | .stxb0 | .stxb1 | .bfa _ | .stws | .bar0 | .exit => 2 * d.i
  | .ldws | .bfb _ | .stts | .bar1 => 2 * d.i + 1
  | _ => 2 * d.i + 2

/-- The arrivals on barrier `1` before a state's event: one per completed row. -/
def D.bc1 (d : D) : Nat :=
  match d.site with
  | .shfl0 => 0
  | _ => d.i

/-- The shuffles before a state's event: the warp-index shuffle, five per row (ten in warp 0),
and the rounds of the current row before it. -/
def D.sc (g : Nat) (d : D) : Nat :=
  match d.site with
  | .shfl0 => 0
  | .ldxa | .stxa0 | .stxa1 | .ldxb | .stxb0 | .stxb1 | .exit => 1 + 5 * (1 + w0 g) * d.i
  | .bfa k => 1 + 5 * (1 + w0 g) * d.i + k
  | .stws | .bar0 | .ldws => 1 + 5 * (1 + w0 g) * d.i + 5
  | .bfb k => 1 + 5 * (1 + w0 g) * d.i + 5 + k
  | _ => 1 + 5 * (1 + w0 g) * d.i + 5 + 5 * w0 g

/-! ### The data of a row -/

/-- The value the bytes of a read event rebuild to (`b32 0` for another event). -/
def rdv : Option Event → Value
  | some ⟨_, .rd _ bs⟩ => match rebuild 3 bs with
    | .ok v => v
    | .error _ => b32 0
  | _ => b32 0

/-- The values of the four reads at positions `p`, ..., `p + 3`. -/
def rv4 (es : List Event) (p : Nat) : List Value :=
  [rdv es[p]?, rdv es[p + 1]?, rdv es[p + 2]?, rdv es[p + 3]?]

/-- The value a shuffle event received (`b32 0` for another event). -/
def recvOf : Option Event → Value
  | some ⟨_, .shfl _ _ _ _ recv _⟩ => recv
  | _ => b32 0

/-- The data a state of a row holds, from the earlier events `es` of its row. -/
structure RowData (P : Params) (g : Nat) (d : D) (es : List Event) : Prop where
  acc : d.site.vload = true → d.acc = (rv4 es (rowBase g d.i + d.vbase g)).take d.sub
  xa : d.site.inRow = true → 4 ≤ d.pos g → d.xa = rv4 es (rowBase g d.i)
  xb : d.site.inRow = true → 16 ≤ d.pos g → d.xb = rv4 es (rowBase g d.i + 12)
  ra : d.site.inRow = true → ∀ k < 5, 24 + k < d.pos g →
    d.ra k = recvOf es[rowBase g d.i + 24 + k]?
  u : d.site.inRow = true → g % 256 < 32 → 30 + l0 g + l8 g ≤ d.pos g →
    d.u = if g % 256 < 8 then rdv es[rowBase g d.i + 30 + l0 g]? else b32 0
  rb : d.site.inRow = true → g % 256 < 32 → ∀ k < 5, 30 + l0 g + l8 g + k < d.pos g →
    d.rb k = recvOf es[rowBase g d.i + 30 + l0 g + l8 g + k]?
  tt : d.site.inRow = true → p1 g + 1 < d.pos g → d.tt = rdv es[rowBase g d.i + p1 g + 1]?
  rawa : d.site.inRow = true → p1 g + 6 ≤ d.pos g → d.pos g < p1 g + 18 →
    d.raw = rv4 es (rowBase g d.i + p1 g + 2)
  rawb : d.site.inRow = true → p1 g + 22 ≤ d.pos g → d.raw = rv4 es (rowBase g d.i + p1 g + 18)
  rs0a : d.site.inRow = true → p1 g + 10 ≤ d.pos g → d.pos g < p1 g + 26 →
    d.rs0 = rv4 es (rowBase g d.i + p1 g + 6)
  rs0b : d.site.inRow = true → p1 g + 26 ≤ d.pos g → d.rs0 = rv4 es (rowBase g d.i + p1 g + 22)
  rs1a : d.site.inRow = true → p1 g + 14 ≤ d.pos g → d.pos g < p1 g + 18 →
    d.rs1 = rv4 es (rowBase g d.i + p1 g + 10)
  rs1b : d.site.inRow = true → p1 g + 30 ≤ d.pos g → d.rs1 = rv4 es (rowBase g d.i + p1 g + 26)

/-! ### Register-free site templates and events -/

/-- The template a site's instruction makes (register-free). -/
def SiteTmpl (P : Params) (g : Nat) (d : D) : Tmpl → Prop :=
  match d.site with
  | .shfl0 => fun m => ∃ k, m = .shfl .idx (b32 (g % 256 / 32)) 0 31 k
  | .ldxa => fun m => ∃ k, m = .read (vacc .global 0 (P.I + off g d.i) d.sub) k
  | .stxa0 => fun m => ∃ u, m = .write (vacc .shared (g / 256) (P.S + 32 * (g % 256)) d.sub)
      (xw d.xa d.sub).toBytes u
  | .stxa1 => fun m => ∃ u, m = .write (vacc .shared (g / 256) (P.S + 32 * (g % 256) + 16) d.sub)
      (xw d.xa (4 + d.sub)).toBytes u
  | .ldxb => fun m => ∃ k, m = .read (vacc .global 0 (P.I + off g d.i + 4096) d.sub) k
  | .stxb0 => fun m => ∃ u, m = .write (vacc .shared (g / 256) (P.S + 32 * (g % 256) + 8192) d.sub)
      (xw d.xb d.sub).toBytes u
  | .stxb1 => fun m => ∃ u, m = .write (vacc .shared (g / 256) (P.S + 32 * (g % 256) + 8208) d.sub)
      (xw d.xb (4 + d.sub)).toBytes u
  | .bfa k => fun m => ∃ fn, m = .shfl .bfly (bsumV (ssqV d) d.ra k) (bfOff k) 31 fn
  | .stws => fun m => ∃ u, m = .write
      { loc := ⟨.shared, g / 256, P.S + 4 * (g % 256 / 32) + 16384⟩, size := 4 }
      (bsumV (ssqV d) d.ra 5).toBytes u
  | .bar0 => fun m => ∃ u, m = .bar 0 u none
  | .ldws => fun m => ∃ k, m = .read
      { loc := ⟨.shared, g / 256, P.S + 4 * (g % 256 % 32) + 16384⟩, size := 4 } k
  | .bfb k => fun m => ∃ fn, m = .shfl .bfly (bfbOp d k) (bfOff k) 31 fn
  | .stts => fun m => ∃ u, m = .write { loc := ⟨.shared, g / 256, P.S + 16384⟩, size := 4 }
      (bsumV d.u d.rb 5).toBytes u
  | .bar1 => fun m => ∃ u, m = .bar 0 u none
  | .ldts => fun m => ∃ k, m = .read { loc := ⟨.shared, g / 256, P.S + 16384⟩, size := 4 } k
  | .ldwa => fun m => ∃ k, m = .read (vacc .global 0 (P.W + 16 * (g % 256)) d.sub) k
  | .ldsa0 => fun m => ∃ k, m = .read (vacc .shared (g / 256) (P.S + 32 * (g % 256)) d.sub) k
  | .ldsa1 => fun m => ∃ k, m = .read (vacc .shared (g / 256) (P.S + 32 * (g % 256) + 16) d.sub) k
  | .stoa => fun m => ∃ u, m = .write (vacc .global 0 (P.O + off g d.i) d.sub)
      (outV d.raw d.rs0 d.rs1 (cpair d.tt) d.sub).toBytes u
  | .ldwb => fun m => ∃ k, m = .read (vacc .global 0 (P.W + 16 * (g % 256) + 4096) d.sub) k
  | .ldsb0 => fun m => ∃ k, m = .read
      (vacc .shared (g / 256) (P.S + 32 * (g % 256) + 8192) d.sub) k
  | .ldsb1 => fun m => ∃ k, m = .read
      (vacc .shared (g / 256) (P.S + 32 * (g % 256) + 8208) d.sub) k
  | .stob => fun m => ∃ u, m = .write (vacc .global 0 (P.O + off g d.i + 4096) d.sub)
      (outV d.raw d.rs0 d.rs1 (cpair d.tt) d.sub).toBytes u
  | .bar2 => fun m => ∃ u, m = .bar 1 u none
  | .exit => fun m => m = .exit

/-- The event of a state's site. -/
def SiteEvent (Pcs : SitePcs) (P : Params) (g : Nat) (d : D) (e : Event) : Prop :=
  ∃ m o, SiteTmpl P g d m ∧ Fires (Pcs.pc d.site) m e o

/-! ### Per-thread refinement contract -/

/-- Per-thread facts of a consistent execution, parameterized by abstract site PCs. -/
structure ThreadFacts (Pcs : SitePcs) (P : Params) (L : Launch) (X : Execution) : Prop where
  /-- Every launched thread is followed at every index. -/
  tracked : ∀ g k, g < L.threads → stateAt P X g k ≠ some none
  /-- Every non-UB event fires from a followed state. -/
  state_of_get : ∀ {g k : Nat} {e : Event}, X.get (g, k) = some e →
    (∀ pc f, e ≠ ⟨pc, .ub f⟩) → ∃ d, stateAt P X g k = some (some d)
  /-- A followed state satisfies its invariant. -/
  inv : ∀ {g k : Nat} {d : D}, g < L.threads → stateAt P X g k = some (some d) → Inv P g d
  /-- An event of a followed thread is its state's site event. -/
  event : ∀ {g k : Nat} {e : Event} {d : D}, g < L.threads → X.get (g, k) = some e →
    stateAt P X g k = some (some d) → SiteEvent Pcs P g d e
  /-- A followed state's event is at its position. -/
  index : ∀ {g k : Nat} {d : D}, g < L.threads → k ≤ (X.tr g).length →
    stateAt P X g k = some (some d) → k = d.idx g
  /-- The barrier arrivals and shuffles before a followed state's event. -/
  counts : ∀ {g k : Nat} {d : D}, g < L.threads → stateAt P X g k = some (some d) →
    ((X.tr g).take k).countP (Execution.isBarId 0) = d.bc0 ∧
    ((X.tr g).take k).countP (Execution.isBarId 1) = d.bc1 ∧
    ((X.tr g).take k).countP Execution.isShfl = d.sc g
  /-- The data a followed state holds. -/
  data : ∀ {g k : Nat} {d : D}, g < L.threads → stateAt P X g k = some (some d) →
    RowData P g d ((X.tr g).take k)
  /-- The machine stops only after an event its transition rejects. -/
  dead : ∀ {g k : Nat}, g < L.threads → k ≤ (X.tr g).length → stateAt P X g k = none →
    ∃ j d e, j < k ∧ stateAt P X g j = some (some d) ∧ X.get (g, j) = some e ∧
      next P g d e = none
  /-- Undefined behaviour comes after the machine stopped. -/
  ub : ∀ {g k pc : Nat} {f : Fault}, g < L.threads → X.get (g, k) = some ⟨pc, .ub f⟩ →
    stateAt P X g k = none
  /-- A thread whose run has not ended reaches a concrete state whose template is its site's. -/
  fire : ∀ {g : Nat} {t : TState} {d : D}, g < L.threads →
    Run kernel Prod L g {} (X.tr g) (some t) →
    stateAt P X g (X.tr g).length = some (some d) →
    ∃ t1 m, Relation.ReflTransGen (Tau kernel Prod L g) t t1 ∧ t1.pc = Pcs.pc d.site ∧
      out kernel Prod L g t1 = .ev m ∧ SiteTmpl P g d m
  /-- Every thread performs at most `80 * (P.Bt + 1) + 3` counted events. -/
  count_le : ∀ g < L.threads, (X.tr g).countP Event.counts ≤ 80 * (P.Bt + 1) + 3
  /-- Static kernel flags proved once in `Ref/` from `Cert/Exhaustive.lean`. -/
  noTma : kernel.NoTma
  noBarArrive : kernel.NoBarArrive
  bar0_aligned : kernel.alignedAt Pcs.bar0 = true
  bar1_aligned : kernel.alignedAt Pcs.bar1 = true
  bar2_aligned : kernel.alignedAt Pcs.bar2 = true

end
end PTX.Kernels.RmsNorm.Proof

-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Math.Online
import Mathlib.Analysis.SpecialFunctions.Log.Base

public section

/-! # The log-sum-exp of a row (`Math/Lse.lean`, Flow-free)

State-free math of the correction warps' LSE store. The code stores
`(s · m + log₂ rs) · ln2F` for a row with sum `rs ≠ 0` and maximum `m` (`s` the exponent scale,
`ln2F` the `f32` constant `0f3F317218`), and `-∞` for a zero sum:

* `ln2_abi`: the specification's `abiFloat 0x3F317218` is `ln2F`;
* `lse_of_scaled` / `lse_eq`: when `rs = 2^(-(s·m)) · mass` with `mass > 0`, the stored real is
  the specification's `lse` (`ln2F · log₂ mass`);
* `keyCount_pos`, `mass_pos`: a valid row has a key, so its mass is positive;
* the extended-real steps of the store (`scale_mul`, `scaled_ne_top`, `add_log`, `add_log_bot`,
  `mul_ln2`, `lseE_coe`, `lseE_bot`): with a finite maximum the extended-real LSE is the real one,
  with `m = -∞` (the zero-mass case) it is `-∞`.

Ported from the old `Correction/{LseBase,ScaleBase}.lean`, `Correction/Data/Values.lean` and
`Protocol/Values/{CorrVals,Final}.lean` (the state-free parts). -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Math
open PTX PTX.Assumption

noncomputable section

/-! ### The constant `ln 2` -/

/-- The real number of the `f32` constant `0f3F317218` (the code's `ln 2`). -/
abbrev ln2F : ℝ := 1453635 / 2097152

theorem ln2F_pos : 0 < ln2F := by norm_num

/-- The specification's `ln 2` constant is the code's. -/
theorem ln2_abi : abiFloat 0x3F317218 = ln2F := by
  have h : f32Value 0x3F317218 = some (1453635 / 2097152) := by
    norm_num [f32Value, FloatFmt.decode, FloatFmt.layout, Layout.decode, Layout.fieldVal,
      Layout.magnitude, Layout.bias, Layout.width, FVal.num]
  simp [abiFloat, h]

/-- The exponent scale as the specification reads it is positive. -/
theorem abiFloat_scale_pos {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    0 < abiFloat p.scaleLog2Bits := scl_pos hp

/-! ### The real LSE -/

/-- The scaled maximum plus the log of the scaled sum is the log of the mass, times a constant. -/
theorem lse_of_scaled (s m k : ℝ) {y : ℝ} (hy : 0 < y) :
    (s * m + Real.logb 2 ((2 : ℝ) ^ (-(s * m)) * y)) * k = k * Real.logb 2 y := by
  rw [PTX.Numeric.OnlineFold.log_scaled hy]
  ring

/-- **The stored LSE of a row is the specification's**: when the row sum is the mass scaled by
`2^(-(s·m))` for the row's scale `s` and maximum `m`. -/
theorem lse_eq (p : Params) (b h row : Nat) {rs rm : ℝ}
    (hrs : rs = (2 : ℝ) ^ (-(abiFloat p.scaleLog2Bits * rm)) * mass p b h row)
    (hpos : 0 < mass p b h row) :
    (abiFloat p.scaleLog2Bits * rm + Real.logb 2 rs) * abiFloat 0x3F317218 = lse p b h row := by
  rw [hrs, lse_of_scaled _ _ _ hpos, lse]

/-- A row below the query length has a key. -/
theorem keyCount_pos {p : Params} {b row : Nat} (hq : p.qLength b ≤ p.kLength b)
    (hrow : row < p.qLength b) : 0 < p.keyCount b row := by
  unfold Params.keyCount
  omega

/-- A row with a key has a positive mass. -/
theorem mass_pos {p : Params} {b h row : Nat} (hk : 0 < p.keyCount b row) :
    0 < mass p b h row := by
  unfold mass
  refine Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos (by norm_num) _) ⟨0, ?_⟩
  rw [Finset.mem_range]
  exact hk

/-- A valid row of a launch has a positive mass. -/
theorem mass_pos_of_pre {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) {b h row : Nat}
    (hb : b < p.batch) (hrow : row < p.qLength b) : 0 < mass p b h row :=
  mass_pos (keyCount_pos (hp.lengths b hb).2.1 hrow)

/-! ### The extended-real LSE -/

/-- The code's LSE in the extended reals: `(s · m + log₂ rs) · ln2F`. -/
@[expose] def lseE (s rs : ℝ) (m : EReal) : EReal :=
  ((s : EReal) * m + (Real.logb 2 rs : ℝ)) * (ln2F : ℝ)

/-- The scale times a row maximum: the scale is not zero. -/
theorem scale_mul {s : ℝ} (hs : 0 < s) (x : EReal) :
    mulEReal (s : EReal) x = some ((s : EReal) * x) := by
  simp [mulEReal, hs.ne']

/-- A scaled row maximum below `+∞` is below `+∞`. -/
theorem scaled_ne_top {s : ℝ} (hs : 0 < s) {x : EReal} (hx : x ≠ ⊤) : (s : EReal) * x ≠ ⊤ := by
  induction x using EReal.rec with
  | bot => simp [EReal.coe_mul_bot_of_pos hs]
  | coe x => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
  | top => exact absurd rfl hx

/-- Plus the logarithm of a row sum. -/
theorem add_log (x : EReal) (r : ℝ) : addEReal x (r : EReal) = some (x + r) := by
  simp [addEReal]

/-- Plus `-∞`, from a scaled maximum below `+∞`. -/
theorem add_log_bot {s : ℝ} (hs : 0 < s) {x : EReal} (hx : x ≠ ⊤) :
    addEReal ((s : EReal) * x) ⊥ = some ⊥ := by
  simp [addEReal, scaled_ne_top hs hx]

/-- Times the constant. -/
theorem mul_ln2 (x : EReal) : mulEReal x ((ln2F : ℝ) : EReal) = some (x * ln2F) := by
  have h : ((ln2F : ℝ) : EReal) ≠ 0 := by rw [Ne, EReal.coe_eq_zero]; norm_num
  simp [mulEReal, h]

/-- With a finite maximum, the extended-real LSE is the real one. -/
theorem lseE_coe (s rs m : ℝ) :
    lseE s rs (m : EReal) = (((s * m + Real.logb 2 rs) * ln2F : ℝ) : EReal) := by
  simp only [lseE, ← EReal.coe_mul, ← EReal.coe_add]

/-- With the maximum `-∞` (every score masked, a zero mass), the extended-real LSE is `-∞`. -/
theorem lseE_bot {s : ℝ} (hs : 0 < s) (rs : ℝ) : lseE s rs ⊥ = ⊥ := by
  simp only [lseE, EReal.coe_mul_bot_of_pos hs, EReal.bot_add]
  exact EReal.bot_mul_coe_of_pos ln2F_pos

end
end PTX.Kernels.TmlFa4Fwd.Proof.Math

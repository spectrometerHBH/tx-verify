-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Proof.Iface.Values
public import Kernels.TmlFa4Fwd.Proof.Math.Lse
import Mathlib.Tactic.FieldSimp

public section

/-! # The algebra of a row's final values (`Math/Attention.lean`, Flow-free)

State-free math of the value chain's last step. A softmax lane's row data is the online fold
(`Fold`) of the weights `weightOf p t row S` of the scores `S` it loaded (`Iface.SoftLink`).
When those scores are the specification's dot products at the row's unmasked keys
(`ScoresAre`), the weights are the specification's (`weightOf_eq`, `fold_spec`), they sum to
the row's mass (`weights_mass`), and so:

* `acc_final`: an accumulator rescaled by the factors is, after the last round, the last scale
  times the row's weighted sum of the values;
* `final_attention`: that accumulator over the row sum is the row's attention (`final_div`: the
  correction lane's guarded reciprocal is the plain one, the row sum being positive, `rs_pos`);
* `row_lse`: the row sum and maximum give the row's log-sum-exp.

Ported from the state-free parts of the old `Protocol/Values/Final.lean`. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Math
open PTX PTX.Numeric.OnlineFold
open PTX.Kernels.TmlFa4Fwd.Proof.Iface (Tile TileOk weightOf biasAt)

noncomputable section

variable {p : Params} {t : Tile} {row : Nat}

/-- The specification's dot product of Q's `row` and the key of round `u`, column `k`. -/
@[expose] def specDot (p : Params) (t : Tile) (row u k : Nat) : ℝ :=
  ∑ d ∈ Finset.range 128, p.q (p.qOffset t.batch + row) t.head d *
    p.k (p.page t.batch (t.key u k / 16)) (t.head / 6) (t.key u k % 16) d

/-- The specification's weight of round `u`, column `k` of `row`: zero for a masked key. -/
@[expose] def specW (p : Params) (t : Tile) (row u k : Nat) : ℝ :=
  if t.key u k < p.keyCount t.batch row then TmlFa4Fwd.weight p t.batch t.head row (t.key u k)
  else 0

/-- The scores `S` are the specification's dot products at the row's unmasked keys. -/
@[expose] def ScoresAre (p : Params) (t : Tile) (row : Nat) (S : Nat → Nat → ℝ) : Prop :=
  ∀ u < t.n, ∀ k < 128, t.key u k < p.keyCount t.batch row → S u k = specDot p t row u k

/-- The values `V` (of one column `d`) are the specification's at the row's unmasked keys. -/
@[expose] def ValuesAre (p : Params) (t : Tile) (row d : Nat) (V : Nat → Nat → ℝ) : Prop :=
  ∀ u < t.n, ∀ k < 128, t.key u k < p.keyCount t.batch row →
    V u k = p.v (p.page t.batch (t.key u k / 16)) (t.head / 6) (t.key u k % 16) d

/-- The row's weighted sum of the values of column `d` (the attention's numerator). -/
@[expose] def numer (p : Params) (b h row d : Nat) : ℝ :=
  ∑ j ∈ Finset.range (p.keyCount b row),
    TmlFa4Fwd.weight p b h row j * p.v (p.page b (j / 16)) (h / 6) (j % 16) d

/-- **The weights of the loaded scores are the specification's.** -/
theorem weightOf_eq {S : Nat → Nat → ℝ} (hS : ScoresAre p t row S) {u k : Nat} (hu : u < t.n)
    (hk : k < 128) : weightOf p t row S u k = specW p t row u k := by
  unfold weightOf specW
  by_cases h : t.key u k < p.keyCount t.batch row
  · rw [ite_eq_left h, ite_eq_left h, hS u hu k hk h]
    simp only [TmlFa4Fwd.weight, score, specDot, biasAt]
  · rw [ite_eq_right h, ite_eq_right h]

/-- **The fold of the loaded scores is the fold of the specification's weights.** -/
theorem fold_spec {S : Nat → Nat → ℝ} (hS : ScoresAre p t row S) {P : Nat → Nat → ℝ}
    {c f : Nat → ℝ} {rs : ℝ} (hF : Fold t.n (weightOf p t row S) P c f rs) :
    Fold t.n (specW p t row) P c f rs := by
  have hw := fun {u k : Nat} (hu : u < t.n) (hk : k < 128) => weightOf_eq hS hu hk
  refine ⟨hF.pos, fun u hu k hk => ?_, fun u hu => ?_, hF.le, ?_⟩
  · rw [hF.prob u hu k hk, hw hu hk]
  · rcases hF.factor u hu with h | h
    · exact .inl h
    · exact .inr fun v hv k hk => (hw (by omega) hk).symm.trans (h v hv k hk)
  · rw [hF.sum]
    congr 1
    exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun k hk =>
      hw (Finset.mem_range.mp hu) (Finset.mem_range.mp hk)

/-- **The specification's weights of a row sum to its mass**, when the tile's blocks hold the
row's keys. -/
theorem weights_mass (hkeys : p.keyCount t.batch row ≤ 128 * t.n) :
    ∑ u ∈ Finset.range t.n, ∑ k ∈ Finset.range 128, specW p t row u k =
      mass p t.batch t.head row :=
  visit_sum_lt hkeys _

/-- A valid row of a tile within the parameters has a positive mass. -/
theorem mass_pos_row {L : Launch} {m : Mem0} (hp : Pre p L m) (hok : TileOk p t) {st ρ : Nat}
    (hv : t.Valid p st ρ) : 0 < mass p t.batch t.head (t.rowOf st ρ) :=
  mass_pos_of_pre hp hok.batch hv

/-- **The row sum of a row with a positive mass is positive.** -/
theorem rs_pos {P : Nat → Nat → ℝ} {c f : Nat → ℝ} {rs : ℝ}
    (hF : Fold t.n (specW p t row) P c f rs) (hn : 0 < t.n)
    (hkeys : p.keyCount t.batch row ≤ 128 * t.n) (hm : 0 < mass p t.batch t.head row) :
    0 < rs := by
  rw [hF.sum, weights_mass hkeys]
  exact mul_pos (hF.pos _ (by omega)) hm

/-- **A round without a rescale** has the factor one: the factor is at most one. -/
theorem factor_one {n : Nat} {w P : Nat → Nat → ℝ} {c f : Nat → ℝ} {rs : ℝ}
    (hF : Fold n w P c f rs) {u : Nat} (hu : u < n) (h1 : 1 ≤ f u) : f u = 1 :=
  le_antisymm (hF.le u hu) h1

/-- **The accumulator after the last round** is the last scale times the row's weighted sum of
the values: `a 0` is round 0's products and `a (u + 1)` rescales `a u` by the factor of round
`u + 1` before adding that round's products. -/
theorem acc_final {P : Nat → Nat → ℝ} {c f : Nat → ℝ} {rs : ℝ}
    (hF : Fold t.n (specW p t row) P c f rs) (hn : 0 < t.n)
    (hkeys : p.keyCount t.batch row ≤ 128 * t.n) {d : Nat} {V : Nat → Nat → ℝ}
    (hV : ValuesAre p t row d V) {a : Nat → ℝ}
    (h0 : a 0 = ∑ k ∈ Finset.range 128, P 0 k * V 0 k)
    (hs : ∀ u, u + 1 < t.n → a (u + 1) = a u * f (u + 1) +
      ∑ k ∈ Finset.range 128, P (u + 1) k * V (u + 1) k) :
    a (t.n - 1) = c (t.n - 1) * numer p t.batch t.head row d := by
  rw [hF.acc_eq h0 hs (t.n - 1) (by omega), show t.n - 1 + 1 = t.n by omega]
  congr 1
  rw [numer, ← visit_sum_lt hkeys (fun j => TmlFa4Fwd.weight p t.batch t.head row j *
    p.v (p.page t.batch (j / 16)) (t.head / 6) (j % 16) d)]
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun k hk => ?_
  have hu := Finset.mem_range.mp hu
  have hk := Finset.mem_range.mp hk
  unfold specW Tile.key
  by_cases hkey : t.key u k < p.keyCount t.batch row
  · unfold Tile.key at hkey
    rw [ite_eq_left hkey, ite_eq_left hkey, hV u hu k hk hkey]
    rfl
  · unfold Tile.key at hkey
    rw [ite_eq_right hkey, ite_eq_right hkey, zero_mul]

/-- **The last accumulator over the row sum is the row's attention.** -/
theorem final_attention {P : Nat → Nat → ℝ} {c f : Nat → ℝ} {rs : ℝ}
    (hF : Fold t.n (specW p t row) P c f rs) (hn : 0 < t.n)
    (hkeys : p.keyCount t.batch row ≤ 128 * t.n) {d : Nat} {x : ℝ}
    (hx : x = c (t.n - 1) * numer p t.batch t.head row d) :
    x * rs⁻¹ = attention p t.batch t.head row d := by
  rw [hF.mean hn hx, weights_mass hkeys]
  rfl

/-- The correction lane's guarded reciprocal of a positive row sum is the plain one. -/
theorem final_div {x rs : ℝ} (hrs : 0 < rs) :
    x * (if rs ≠ 0 then rs⁻¹ else 1) = x * rs⁻¹ := by
  rw [ite_eq_left hrs.ne']

/-- **The row sum and maximum give the row's log-sum-exp.** -/
theorem row_lse {P : Nat → Nat → ℝ} {c f : Nat → ℝ} {rs rm : ℝ}
    (hF : Fold t.n (specW p t row) P c f rs)
    (hc : c (t.n - 1) = (2 : ℝ) ^ (-(abiFloat p.scaleLog2Bits * rm)))
    (hkeys : p.keyCount t.batch row ≤ 128 * t.n) (hm : 0 < mass p t.batch t.head row) :
    (abiFloat p.scaleLog2Bits * rm + Real.logb 2 rs) * abiFloat 0x3F317218 =
      lse p t.batch t.head row := by
  refine lse_eq p t.batch t.head row ?_ hm
  rw [hF.sum, weights_mass hkeys, hc]

/-- `row_lse` with the code's `ln 2` constant (`Iface.CorrValues.lse`). -/
theorem row_lse_ln2 {P : Nat → Nat → ℝ} {c f : Nat → ℝ} {rs rm : ℝ}
    (hF : Fold t.n (specW p t row) P c f rs)
    (hc : c (t.n - 1) = (2 : ℝ) ^ (-(abiFloat p.scaleLog2Bits * rm)))
    (hkeys : p.keyCount t.batch row ≤ 128 * t.n) (hm : 0 < mass p t.batch t.head row) :
    (abiFloat p.scaleLog2Bits * rm + Real.logb 2 rs) * ln2F = lse p t.batch t.head row := by
  rw [← ln2_abi]
  exact row_lse hF hc hkeys hm

end
end PTX.Kernels.TmlFa4Fwd.Proof.Math

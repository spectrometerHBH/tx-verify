-- SPDX-License-Identifier: Apache-2.0
module

public import Kernels.TmlFa4Fwd.Spec
public import Kernels.TmlFa4Fwd.Proof.Lib.Fold
public import Lemmas.Arith.Real.OnlineFold
public import Assumption.IdealReal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

public section

/-! # The online softmax algebra of a softmax lane (`Math/Online.lean`, Flow-free)

State-free math of the softmax rounds, parametric in the exponent scale `c : ℝ` (the kernel's
`scl p`, the number of parameter word 12):

* the per-round quantities: `scale c M = 2^(-c·M)`, `weight c x = 2^(c·x)` (`0` at `-∞`), and the
  code's probability `prob c M x = 2^(x·c + M·(-c))` (`0` at `-∞`), with `prob_eq`
  (`prob = scale · weight`);
* the rescale factor of a later round, `carry` (`1` when the maximum is kept, `2^(c·(mr - m'))`
  when it is replaced, `0` from `-∞`), with `carry_le` (at most `1` under the code's keep test
  `keepTest`), `carry_nonneg` and `carry_ratio` (the ratio of the scales);
* `fold_of_rounds`: the per-round sums and factors give `PTX.Numeric.OnlineFold.Fold`;
* the reduction order of the row sum (`stripe`, `reduce`, `reduce_total`, `seeded_total`);
* the code's scaled-score FMA in the extended reals (`shift`, `shift_eval`, `fma_lane`);
* the positive scale words of a launch (`scale_word`, `scl_pos`, `s14_pos`).

Ported from the old `Softmax/Data/{Round,Fold,Rescale,Masked,MaxSum,SumPos,FirstSum,SeededSum,
Exponent}.lean`, `Softmax/{ProdEq,Scales,NegScale}.lean`, keeping only the state-free math. -/

namespace PTX.Kernels.TmlFa4Fwd.Proof.Math
open PTX PTX.Assumption
open PTX.Kernels.TmlFa4Fwd.Proof.Softmax (rowSumT rowSumT_eq)

noncomputable section

/-! ### Scale, weight and probability -/

/-- The scale of a round whose subtracted maximum is `M`: `2^(-c·M)`. -/
@[expose] def scale (c : ℝ) (M : EReal) : ℝ := (2 : ℝ) ^ (-c * M.toReal)

/-- The weight of a score: `2^(c·x)`, and `0` for a masked score. -/
@[expose] def weight (c : ℝ) (x : EReal) : ℝ :=
  if x = ⊥ then 0 else (2 : ℝ) ^ (c * x.toReal)

/-- The code's probability of a score `x` under the subtracted maximum `M`. -/
@[expose] def prob (c : ℝ) (M x : EReal) : ℝ :=
  if x = ⊥ then 0 else Real.rpow 2 (x.toReal * c + M.toReal * -c)

theorem scale_pos (c : ℝ) (M : EReal) : 0 < scale c M := Real.rpow_pos_of_pos (by norm_num) _

theorem weight_nonneg (c : ℝ) (x : EReal) : 0 ≤ weight c x := by
  unfold weight
  split
  · exact le_rfl
  · exact (Real.rpow_pos_of_pos (by norm_num) _).le

theorem prob_nonneg (c : ℝ) (M x : EReal) : 0 ≤ prob c M x := by
  unfold prob
  split
  · exact le_rfl
  · exact (Real.rpow_pos_of_pos (by norm_num) _).le

@[simp] theorem weight_bot (c : ℝ) : weight c ⊥ = 0 := by simp [weight]

@[simp] theorem prob_bot (c : ℝ) (M : EReal) : prob c M ⊥ = 0 := by simp [prob]

/-- The probability is the scale times the weight. -/
theorem prob_eq (c : ℝ) (M x : EReal) : prob c M x = scale c M * weight c x := by
  by_cases h : x = ⊥
  · simp [prob, weight, h]
  · simp only [prob, weight, h, ite_false, scale, Real.rpow_eq_pow]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring

/-- The 128 probabilities of a round's masked scores sum to zero. -/
theorem sum_prob_masked (c : ℝ) (M : EReal) {x : Nat → EReal} (h : ∀ i < 128, x i = ⊥) :
    ∑ i ∈ Finset.range 128, prob c M (x i) = 0 :=
  Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_range.mp hi), prob_bot]

/-- A round's probabilities sum to its scale times its weights. -/
theorem sum_prob (c : ℝ) (M : EReal) (x : Nat → EReal) :
    ∑ i ∈ Finset.range 128, prob c M (x i) =
      scale c M * ∑ i ∈ Finset.range 128, weight c (x i) := by
  simp only [prob_eq, Finset.mul_sum]

/-! ### The rescale factor -/

/-- The code's keep test of a later round: keep the maximum `mr` before the round when the
candidate maximum `cand` exceeds it by at most `8 / c` (`c·(mr - cand) ≥ -8`). -/
@[expose] def keepTest (c mr cand : ℝ) : Bool :=
  erealCompare .ge (((c * (mr + -cand) : ℝ) : EReal)) ((-(8 : ℝ) : ℝ) : EReal)

/-- The rescale factor of a later round: from `-∞` (`mf = false`) `0`; from the finite maximum
`mr`, `1` when kept, else `2^(c·(mr - cand))`. -/
@[expose] def carry (c : ℝ) (mf : Bool) (mr : ℝ) (keep : Bool) (cand : ℝ) : ℝ :=
  bif mf then (bif keep then 1 else Real.rpow 2 (c * (mr + -cand))) else 0

theorem carry_nonneg (c : ℝ) (mf : Bool) (mr : ℝ) (keep : Bool) (cand : ℝ) :
    0 ≤ carry c mf mr keep cand := by
  unfold carry
  cases mf
  · exact le_rfl
  · cases keep
    · exact (Real.rpow_pos_of_pos (by norm_num) _).le
    · exact zero_le_one

/-- Under the code's keep test the rescale factor is at most one. -/
theorem carry_le (c : ℝ) (mf : Bool) (mr cand : ℝ) :
    carry c mf mr (keepTest c mr cand) cand ≤ 1 := by
  unfold carry keepTest
  cases mf
  · exact zero_le_one
  · simp only [Bool.cond_true, erealCompare, ge_iff_le, EReal.coe_le_coe_iff]
    by_cases h : -8 ≤ c * (mr + -cand) <;>
      simp only [h, decide_true, decide_false, Bool.cond_true, Bool.cond_false]
    · exact le_rfl
    · rw [Real.rpow_eq_pow]
      apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      have := lt_of_not_ge h
      linarith

/-- The ratio of the scales of two finite maxima. -/
theorem scale_ratio (c a b : ℝ) :
    scale c (b : EReal) / scale c (a : EReal) = Real.rpow 2 (c * (a + -b)) := by
  simp only [scale, EReal.toReal_coe, Real.rpow_eq_pow]
  rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- From a finite maximum, the rescale factor is the ratio of the scale of the new maximum
(`mr` when kept, else `cand`) to that of `mr`. -/
theorem carry_ratio (c mr : ℝ) (keep : Bool) (cand : ℝ) :
    carry c true mr keep cand =
      scale c (((if keep = true then mr else cand : ℝ)) : EReal) / scale c (mr : EReal) := by
  rw [scale_ratio]
  cases keep
  · rfl
  · simp only [carry, Bool.cond_true, ite_true, add_neg_cancel, mul_zero, Real.rpow_eq_pow,
      Real.rpow_zero]

/-! ### The online fold -/

/-- The protocol's fold from the per-round subtracted maxima `M`, scores `x`, factors `f` and
running sums `s` as the code's reductions compute them. A zero rescale is allowed when every
previous score was masked. -/
theorem fold_of_rounds (c : ℝ) (n : Nat) (hn : 0 < n) (M : Nat → EReal)
    (x : Nat → Nat → EReal) (f s : Nat → ℝ)
    (h0 : s 0 = rowSumT 0 (prob c (M 0) ∘ x 0))
    (hs : ∀ u, u+1 < n → s (u+1) = rowSumT (s u * f (u+1)) (prob c (M (u+1)) ∘ x (u+1)))
    (hf : ∀ u, u+1 < n → f (u+1) = scale c (M (u+1)) / scale c (M u) ∨
      ∀ v ≤ u, ∀ k < 128, x v k = ⊥)
    (hle : ∀ u < n, f u ≤ 1) :
    PTX.Numeric.OnlineFold.Fold n (fun u k => weight c (x u k))
      (fun u k => prob c (M u) (x u k)) (scale c ∘ M) f (s (n-1)) := by
  have pos (u : Nat) : 0 < scale c (M u) := scale_pos c _
  have mass (u : Nat) : ∑ k ∈ Finset.range 128, (prob c (M u) ∘ x u) k =
      scale c (M u) * ∑ k ∈ Finset.range 128, weight c (x u k) := sum_prob c _ _
  have vanishes (u : Nat) (hm : ∀ v ≤ u, ∀ k < 128, x v k = ⊥) :
      ∑ v ∈ Finset.range (u+1), ∑ k ∈ Finset.range 128, weight c (x v k) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    apply Finset.sum_eq_zero
    intro k hk
    simp [hm v (Nat.le_of_lt_succ (Finset.mem_range.mp hv)) k (Finset.mem_range.mp hk)]
  have sums (u : Nat) (hu : u < n) : s u = scale c (M u) *
      ∑ v ∈ Finset.range (u+1), ∑ k ∈ Finset.range 128, weight c (x v k) := by
    induction u with
    | zero => rw [h0, rowSumT_eq, mass, zero_add, Finset.sum_range_one]
    | succ u ih =>
      rw [hs u hu, rowSumT_eq, mass, ih (by omega), Finset.sum_range_succ _ (u+1), mul_add]
      congr 1
      rcases hf u hu with h | h
      · rw [h]
        field_simp [(pos u).ne']
      · rw [vanishes u h]; ring
  refine ⟨fun u _ => pos u, fun u _ k _ => prob_eq c _ _, ?_, hle, ?_⟩
  · intro u hu
    exact (hf u hu).imp_right fun h v hv k hk => by simp [h v hv k hk]
  · simpa [Nat.sub_add_cancel hn] using sums (n-1) (by omega)

/-! ### The reduction order of a row sum -/

/-- One accumulator of a four-way reduction: element `a`, then every fourth. -/
@[expose] def stripe {α : Type} (add : α → α → α) (w : Nat → α) (a : Nat) : Nat → α
  | 0 => w a
  | n+1 => add (stripe add w a n) (w (a+4*(n+1)))

/-- The code's four-accumulator reduction of 64 pairs. -/
@[expose] def reduce {α : Type} (add : α → α → α) (w : Nat → α) : α :=
  let lane a := stripe add w a 15
  add (add (lane 0) (lane 1)) (add (lane 2) (lane 3))

/-- The pairwise sum of a packed pair. -/
@[expose] def plusR (a b : ℝ × ℝ) : ℝ × ℝ := (a.1+b.1, a.2+b.2)

/-- The 64 pairs of a row of 128 weights, the first seeded with `(seed, 0)`. -/
@[expose] def seededR (seed : ℝ) (w : Nat → ℝ) (j : Nat) : ℝ × ℝ :=
  let x := (w (2*j), w (2*j+1))
  if j = 0 then plusR (seed,0) x else x

/-- The code's reduction of the 128 weights then its horizontal add is the row sum from `0`. -/
theorem reduce_total (w : Nat → ℝ) :
    let r := reduce plusR (fun j => (w (2*j), w (2*j+1)))
    r.1+r.2 = rowSumT 0 w := by
  dsimp only [reduce, stripe, plusR, rowSumT]
  simp only [Nat.reduceMul, Nat.reduceAdd, zero_add]

/-- The seeded reduction then its horizontal add is the row sum from the seed. -/
theorem seeded_total (seed : ℝ) (w : Nat → ℝ) :
    let r := reduce plusR (seededR seed w)
    r.1+r.2 = rowSumT seed w := by
  dsimp only [reduce, stripe, plusR, seededR, rowSumT]
  simp only [Nat.reduceMul, Nat.reduceAdd, ite_true, zero_add,
    show ∀ n : Nat, n + 1 = 0 ↔ False from fun n => ⟨Nat.succ_ne_zero n, False.elim⟩]
  norm_num

/-! ### The scaled-score FMA in the extended reals -/

theorem addEReal_coe (x y : ℝ) : addEReal (x : EReal) (y : EReal) = some ((x + y : ℝ) : EReal) := by
  rw [addEReal, ite_eq_right (by simp)]
  push_cast
  rfl

theorem mulEReal_coe (x y : ℝ) : mulEReal (x : EReal) (y : EReal) = some ((x * y : ℝ) : EReal) := by
  rw [mulEReal, ite_eq_right (by simp)]
  push_cast
  rfl

theorem mulEReal_bot_pos {y : ℝ} (hy : 0 < y) : mulEReal ⊥ (y : EReal) = some ⊥ := by
  simp [mulEReal, hy.ne', EReal.bot_mul_coe_of_pos hy]

theorem addEReal_bot_coe (y : ℝ) : addEReal ⊥ (y : EReal) = some ⊥ := by
  simp [addEReal]

/-- A score scaled by `s` and offset by `z`: `-∞` stays `-∞`. -/
@[expose] def shift (x : EReal) (s z : ℝ) : EReal :=
  if x = ⊥ then ⊥ else ((x.toReal * s + z : ℝ) : EReal)

/-- The code's FMA of a score below `+∞` by a positive scale and an offset. -/
theorem shift_eval {s : ℝ} (hs : 0 < s) {x : EReal} (hx : x < ⊤) (z : ℝ) :
    (mulEReal x (s : EReal)).bind (addEReal · (z : EReal)) = some (shift x s z) := by
  by_cases hb : x = ⊥
  · subst x
    simp only [shift, ite_true, mulEReal_bot_pos hs, Option.bind_some, addEReal_bot_coe]
  · obtain ⟨a, rfl⟩ : ∃ a : ℝ, x = a := ⟨_, (EReal.coe_toReal hx.ne hb).symm⟩
    simp only [shift, EReal.coe_ne_bot, ite_false, EReal.toReal_coe, mulEReal_coe,
      Option.bind_some, addEReal_coe]

/-- The bias FMA of a bias half (masked when `b = false`). -/
theorem fma_lane {b : Bool} {r t x : ℝ} (ht : 0 < t) :
    (mulEReal (if b = true then (r : EReal) else ⊥) (t : EReal)).bind (addEReal · (x : EReal)) =
      some (if b = true then ((r * t + x : ℝ) : EReal) else ⊥) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, mulEReal_bot_pos ht, Option.bind_some,
      addEReal_bot_coe]
  · simp only [↓reduceIte, mulEReal_coe, Option.bind_some, addEReal_coe]

/-- The shifted score at the round's scale and maximum, read as a real when not masked, is the
code's probability's exponent. -/
theorem shift_prob (c : ℝ) (M x : EReal) (hx : x ≠ ⊥) :
    Real.rpow 2 (shift x c (M.toReal * -c)).toReal = prob c M x := by
  simp only [shift, prob, hx, ite_false, EReal.toReal_coe]

/-! ### The launch's scale words -/

/-- The exponent scale word of the launch: a positive finite `f32` number below `2 ^ 32`. -/
theorem scale_word {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    ∃ s : ℚ, f32Value p.scaleLog2Bits = some s ∧ 0 < s ∧ p.scaleLog2Bits < 2 ^ 32 := by
  obtain ⟨s, t, hs, -, hs0, -⟩ := hp.scales
  exact ⟨s, hs, hs0, (hp.values (12, p.scaleLog2Bits) (by simp [Params.scalarWords])).1⟩

/-- The bias scale word of the launch: a positive finite `f32` number below `2 ^ 32`. -/
theorem invScale_word {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    ∃ t : ℚ, f32Value p.invScaleBits = some t ∧ 0 < t ∧ p.invScaleBits < 2 ^ 32 := by
  obtain ⟨s, t, -, ht, -, ht0⟩ := hp.scales
  exact ⟨t, ht, ht0, (hp.values (14, p.invScaleBits) (by simp [Params.scalarWords])).1⟩

/-- The exponent scale (the kernel's `scl p`) is positive. -/
theorem scl_pos {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    (0 : ℝ) < (((f32Value p.scaleLog2Bits).getD 0 : ℚ) : ℝ) := by
  obtain ⟨s, hs, hs0, -⟩ := scale_word hp
  simpa [hs] using hs0

/-- The bias scale (the kernel's `s14 p`) is positive. -/
theorem s14_pos {p : Params} {L : Launch} {m : Mem0} (hp : Pre p L m) :
    (0 : ℝ) < (((f32Value p.invScaleBits).getD 0 : ℚ) : ℝ) := by
  obtain ⟨t, ht, ht0, -⟩ := invScale_word hp
  simpa [ht] using ht0

end
end PTX.Kernels.TmlFa4Fwd.Proof.Math
